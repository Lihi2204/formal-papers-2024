/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Dylan Zhang, Hanning Zhang,
   Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang, "ScaleBiO:
   Scalable Bilevel Optimization for LLM Data Reweighting", arXiv:2406.19976 (v2),
   https://arxiv.org/abs/2406.19976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19976.HypergradRegularity
public import Papers.arxiv_2406_19976.InnerGap

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Lyapunov Convergence Analysis and Complexity Bounds for ScaleBiO

Joint smoothness and one-step conditional expectation descent for the primal gap `F` and reduced
objective `Γ^α`, Lyapunov potential telescoping (`bilevel_complexity_parametric`), and the general
power-law schedule reduction (`bilevel_complexity_power_schedule`) (Pan et al.,
`arXiv:2406.19976v2`). Concrete Theorem 1 schedule specializations and random-iterate bounds are
proved downstream in `Theorem1Schedules.lean`.

## Main declarations

* Joint smoothness of `primalGap`:
  `Papers.arxiv_2406_19976.primalGapSmoothConst`,
  `Papers.arxiv_2406_19976.hasLipschitzGrad_prodEval_primalGap`,
  `Papers.arxiv_2406_19976.norm_gradFst_primalGap_le`.
* Conditional one-step descent along `ScaleBiOIterate`:
  `Papers.arxiv_2406_19976.ScaleBiOIterate.primalGap_integrable`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.minimaxReducedObj_integrable`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.condExp_primalGap_step_ae_le`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.condExp_minimaxReducedObj_step_ae_le`.
* Lyapunov potential, telescoping, and general power-law reduction:
  `Papers.arxiv_2406_19976.lyapWeightG`, `Papers.arxiv_2406_19976.lyapWeightF`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.lyapunovPotential`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.lyapunovPotential_nonneg`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.integral_lyapunovPotential_succ_le`,
  `Papers.arxiv_2406_19976.bilevel_complexity_parametric`,
  `Papers.arxiv_2406_19976.scaleBiOBaseAlpha`,
  `Papers.arxiv_2406_19976.scaleBiOBaseInnerStep`,
  `Papers.arxiv_2406_19976.scaleBiOBaseOuterStep`,
  `Papers.arxiv_2406_19976.primalGap_le_auxGap_add`,
  `Papers.arxiv_2406_19976.bilevel_complexity_power_schedule`.

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v2`):

* Theorem `\label{thm:bilevel:complexity}` (`acl_latex.tex:380-390`) and Appendix D
  (`acl_latex.tex:783-1045`).

## Formalization Notes

See `README.md#formalization-notes` for Theorem 1:
the `(K^{1/7}, K^{-4/7}, K^{-5/7})` schedule yields `O(σ₂² / (B K^{1/7}))` unless `B ≥ K^{1/7}`
or `σ₂ = 0`, whereas `(K^{1/7}, K^{-5/7}, K^{-5/7})` with `O(1/α)` warm start achieves
`O(K^{-2/7})` and `(K^{1/8}, K^{-5/8}, K^{-3/4})` achieves `O(K^{-1/4})` unconditionally
(proved in `Theorem1Schedules.lean`).
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open MeasureTheory PaperLib.Optimization Set
open scoped RealInnerProductSpace

section PrimalGapSmoothness

/-- Joint gradient Lipschitz constant of `prodEval (primalGap L₁ L₂ α)`. -/
def primalGapSmoothConst (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α : ℝ) : ℝ :=
  ℓ₁₁ + α * auxGapSmoothConst ℓ₂₁ μ₂ + smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂

/-- Defining formula for `primalGapSmoothConst`. -/
theorem primalGapSmoothConst_def (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α : ℝ) :
    primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α =
      ℓ₁₁ + α * auxGapSmoothConst ℓ₂₁ μ₂ + smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by rfl

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}

/-- Nonnegativity of `primalGapSmoothConst` under `ScaleBiOAssumptions` and `0 ≤ α`. -/
theorem primalGapSmoothConst_nonneg (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 0 ≤ α) : 0 ≤ primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α :=
  add_nonneg (add_nonneg h.hℓ₁₁ (mul_nonneg hα (auxGapSmoothConst_nonneg h.hℓ₂₁ h.hμ₂.le)))
    (smoothnessConstantGamma_nonneg h)

private lemma hasLipschitzGrad_add_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) ∧
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x - f₂ x) (fun x ↦ g₁ x - g₂ x) :=
  ⟨⟨add_nonneg h₁.nonneg h₂.nonneg,
      fun x ↦ ((h₁.hasFDerivAt x).add (h₂.hasFDerivAt x)).congr_fderiv (by ext v; simp),
      fun x y ↦ ((congrArg norm (by abel : g₁ x + g₂ x - (g₁ y + g₂ y) =
        (g₁ x - g₁ y) + (g₂ x - g₂ y))).le.trans (norm_add_le _ _)).trans
        ((add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)).trans_eq (by ring))⟩,
   ⟨add_nonneg h₁.nonneg h₂.nonneg,
      fun x ↦ ((h₁.hasFDerivAt x).sub (h₂.hasFDerivAt x)).congr_fderiv (by ext v; simp),
      fun x y ↦ ((congrArg norm (by abel : g₁ x - g₂ x - (g₁ y - g₂ y) =
        (g₁ x - g₁ y) - (g₂ x - g₂ y))).le.trans (norm_sub_le _ _)).trans
        ((add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)).trans_eq (by ring))⟩⟩

private lemma hasLipschitzGrad_const_mul_conv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L c : ℝ} (hc : 0 ≤ c) {f : E → ℝ} {g : E → E} (h : TauCeti.HasLipschitzGrad L f g) :
    TauCeti.HasLipschitzGrad (c * L) (fun x ↦ c * f x) (fun x ↦ c • g x) :=
  ⟨mul_nonneg hc h.nonneg,
    fun x ↦ ((h.hasFDerivAt x).const_mul c).congr_fderiv (by ext v; simp),
    fun x y ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
                 exact (mul_le_mul_of_nonneg_left (h.lipschitz x y) hc).trans_eq (by ring)⟩

/-- Joint gradient Lipschitzness of `prodEval (primalGap L₁ L₂ α)` on `WithLp 2 (H₁ × H₂)` with
constant `primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α` for `2 * ℓ₁₁ / μ₂ < α`. -/
theorem hasLipschitzGrad_prodEval_primalGap (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) :
    TauCeti.HasLipschitzGrad (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α)
      (prodEval (primalGap L₁ L₂ α))
      (fun z ↦ WithLp.toLp 2
        (gradFst L₁ z.fst z.snd - gradFst L₁ z.fst (penalizedOpt L₁ L₂ α z.fst) +
          α • (gradFst L₂ z.fst z.snd - gradFst L₂ z.fst (penalizedOpt L₁ L₂ α z.fst)),
         gradSnd L₁ z.fst z.snd + α • gradSnd L₂ z.fst z.snd)) := by
  have hα0 : 0 ≤ α := (div_nonneg (mul_nonneg zero_le_two h.hℓ₁₁) h.hμ₂.le).trans hα.le
  have hL₁_g : gradient (prodEval L₁) = fun z : WithLp 2 (H₁ × H₂) ↦
      WithLp.toLp 2 (gradFst L₁ z.fst z.snd, gradSnd L₁ z.fst z.snd) :=
    funext fun z ↦ gradient_prodEval_eq (h.L₁_lipGrad.differentiable z)
  have hcomb := (hasLipschitzGrad_add_sub (hasLipschitzGrad_add_sub (hL₁_g ▸ h.L₁_lipGrad)
      (hasLipschitzGrad_const_mul_conv hα0 (hasLipschitzGrad_prodEval_auxGap h))).1
    (hasLipschitzGrad_prodEval_fst_only (H₂ := H₂) (hasLipschitzGrad_minimaxReducedObj h hα))).2
  rw [← primalGapSmoothConst_def, show (fun z : WithLp 2 (H₁ × H₂) ↦
      (prodEval L₁ z + α * prodEval (auxGap L₂) z) -
        prodEval (fun l (_ : H₂) ↦ minimaxReducedObj L₁ L₂ α l) z) = prodEval (primalGap L₁ L₂ α)
      from by ext z; simp [prodEval_def, primalGap_def, upperEnvelope_def, auxGap_def],
    show (fun z : WithLp 2 (H₁ × H₂) ↦
      (WithLp.toLp 2 (gradFst L₁ z.fst z.snd, gradSnd L₁ z.fst z.snd) +
        α • WithLp.toLp 2 (gradFst L₂ z.fst z.snd - gradFst L₂ z.fst (lowerOpt L₂ z.fst),
          gradSnd L₂ z.fst z.snd)) -
        WithLp.toLp 2 (gradient (minimaxReducedObj L₁ L₂ α) z.fst, (0 : H₂))) =
      fun z ↦ WithLp.toLp 2
        (gradFst L₁ z.fst z.snd - gradFst L₁ z.fst (penalizedOpt L₁ L₂ α z.fst) +
          α • (gradFst L₂ z.fst z.snd - gradFst L₂ z.fst (penalizedOpt L₁ L₂ α z.fst)),
         gradSnd L₁ z.fst z.snd + α • gradSnd L₂ z.fst z.snd) from by
      ext z; apply (WithLp.equiv 2 (H₁ × H₂)).injective
      rw [gradient_minimaxReducedObj_eq h hα z.fst]; ext <;> simp [smul_sub]; abel] at hcomb
  exact hcomb

/-- Outer partial gradient bound for `primalGap`:
`‖∇_λ F(λ, w)‖ ^ 2 ≤ (4 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) * primalGap L₁ L₂ α l w` for
`2 * ℓ₁₁ / μ₂ < α`. -/
theorem norm_gradFst_primalGap_le (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) (w : H₂) :
    ‖gradFst L₁ l w - gradFst L₁ l (penalizedOpt L₁ L₂ α l) +
        α • (gradFst L₂ l w - gradFst L₂ l (penalizedOpt L₁ L₂ α l))‖ ^ 2 ≤
      (4 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) * primalGap L₁ L₂ α l w := by
  have hαpos : 0 < α := (div_nonneg (mul_nonneg zero_le_two h.hℓ₁₁) h.hμ₂.le).trans_lt hα
  set wα := penalizedOpt L₁ L₂ α l
  have h1 := norm_gradFst_sub_le_of_hasLipschitzGrad h.L₁_lipGrad l l w wα
  have h2 := norm_gradFst_sub_le_of_hasLipschitzGrad h.L₂_lipGrad l l w wα
  rw [norm_toLp_sub_toLp_snd] at h1 h2
  have htri : ‖gradFst L₁ l w - gradFst L₁ l wα + α • (gradFst L₂ l w - gradFst L₂ l wα)‖ ≤
      (ℓ₁₁ + α * ℓ₂₁) * ‖w - wα‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hαpos.le]; nlinarith)
  have hsq : _ ≤ (ℓ₁₁ + α * ℓ₂₁) ^ 2 * ‖w - wα‖ ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg h.hℓ₁₁
      (mul_nonneg hαpos.le h.hℓ₂₁)) (norm_nonneg _))).2 htri).trans_eq (mul_pow _ _ 2)
  have hdist : ‖w - wα‖ ^ 2 ≤ (4 / (μ₂ * α)) * primalGap L₁ L₂ α l w := by
    rw [div_mul_eq_mul_div, le_div_iff₀' (mul_pos h.hμ₂ hαpos)]
    linarith [quarter_mul_norm_sub_sq_le_primalGap h hα l w]
  exact hsq.trans ((mul_le_mul_of_nonneg_left hdist (sq_nonneg _)).trans_eq (by ring))

end PrimalGapSmoothness

section ConditionalStepBounds

private lemma integrable_inner_conv {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ :=
  (hf.norm.integrable_sq.add hg.norm.integrable_sq).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦
      (norm_inner_le_norm _ _).trans (by
        change _ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2
        nlinarith [two_mul_le_add_sq ‖f ω‖ ‖g ω‖, norm_nonneg (f ω), norm_nonneg (g ω)]))

private lemma memLp_comp_lip_conv {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : ℝ} {f : E → ℝ} {g : E → E} {X : Ω → E}
    (hf : TauCeti.HasLipschitzGrad L f g) (hX : MemLp X 2 μ) : MemLp (fun ω ↦ g (X ω)) 2 μ := by
  refine MemLp.mono' ((memLp_const ‖g 0‖).add (hX.norm.const_mul L))
    (hf.continuous_grad.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hlip := hf.lipschitz (X ω) 0; rw [sub_zero] at hlip
  exact ((congrArg norm (add_sub_cancel (g 0) (g (X ω))).symm).le.trans (norm_add_le _ _)).trans
    (add_le_add le_rfl hlip)

private lemma neg_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) {β : ℝ} (hβ : 0 < β) :
    -⟪a, b⟫ ≤ (β / 2) * ‖a‖ ^ 2 + (1 / (2 * β)) * ‖b‖ ^ 2 := by
  have hident : ((β / 2) * ‖a‖ ^ 2 + (1 / (2 * β)) * ‖b‖ ^ 2) * (2 * β) =
      (β * ‖a‖) ^ 2 + ‖b‖ ^ 2 := by field_simp [hβ.ne']
  exact ((neg_le_abs _).trans (abs_real_inner_le_norm a b)).trans
    (le_of_mul_le_mul_right (by nlinarith [sq_nonneg (β * ‖a‖ - ‖b‖)]) (mul_pos zero_lt_two hβ))

namespace ScaleBiOIterate

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ} {J B : ℕ} {Bu Bw : Fin J → Type*}
  [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
  [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]
  (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)

private lemma lamStochGrad_memLp (k : ℕ) : MemLp (alg.lamStochGrad k) 2 μ := by
  rw [funext (alg.lamStochGrad_def k)]
  exact (alg.g₁Fst_memLp k).add (((alg.g₂FstW_memLp k).sub (alg.g₂FstU_memLp k)).const_smul alg.α)

private lemma condExp_neg_inner_lamStochGrad {v : Ω → H₁} {k : ℕ}
    (hv_meas : AEStronglyMeasurable[ℱ k] v μ) (hv_lp : MemLp v 2 μ) :
    μ[(-alg.ηLam) • fun ω ↦ ⟪v ω, alg.lamStochGrad k ω⟫ | ℱ k] =ᵐ[μ]
      fun ω ↦ (-alg.ηLam) * ⟪v ω, alg.lamTrueGrad k ω⟫ := by
  have hls := alg.lamStochGrad_memLp k
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hv_meas
    (integrable_inner_conv hv_lp hls) (memLp_one_iff_integrable.1 (hls.mono_exponent one_le_two))
  filter_upwards [condExp_smul (μ := μ) (-alg.ηLam) (fun ω ↦ ⟪v ω, alg.lamStochGrad k ω⟫) (ℱ k),
    hpull, alg.condExp_lamGrad_ae_eq k] with ω hsm hpu hce
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  have hp : μ[fun ω' ↦ ⟪v ω', alg.lamStochGrad k ω'⟫ | ℱ k] ω =
      ⟪v ω, μ[alg.lamStochGrad k | ℱ k] ω⟫ := hpu
  rw [hsm, hp, hce]

private lemma condExp_mul_lamStochGrad_sq {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    μ[c • fun ω ↦ ‖alg.lamStochGrad k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ c * ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) +
        ‖alg.lamTrueGrad k ω‖ ^ 2) := by
  filter_upwards [condExp_smul (μ := μ) c (fun ω ↦ ‖alg.lamStochGrad k ω‖ ^ 2) (ℱ k),
    alg.condExp_norm_lamGrad_sq_ae_le k] with ω hsm hvar
  simp only [Pi.smul_apply, smul_eq_mul] at hsm; exact hsm ▸ mul_le_mul_of_nonneg_left hvar hc

/-- Integrability of `primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω)` at step `k`. -/
theorem primalGap_integrable {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (hα : 2 * ℓ₁₁ / μ₂ < alg.α) (k : ℕ) :
    Integrable (fun ω ↦ primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω)) μ := by
  simpa only [prodEval_toLp] using integrable_comp_of_hasLipschitzGrad
    (hasLipschitzGrad_prodEval_primalGap h hα) (memLp_toLp_prod (alg.lam_memLp k) (alg.w_memLp k))

/-- Integrability of `minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω)` at step `k`. -/
theorem minimaxReducedObj_integrable {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (hα : 2 * ℓ₁₁ / μ₂ < alg.α) (k : ℕ) :
    Integrable (fun ω ↦ minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω)) μ :=
  integrable_comp_of_hasLipschitzGrad (hasLipschitzGrad_minimaxReducedObj h hα) (alg.lam_memLp k)

/-- One-step conditional expectation descent bound for `primalGap` along `ScaleBiOIterate` when
`2 * ℓ₁₁ / μ₂ < alg.α`, `alg.ηw * primalGapSmoothConst ... ≤ 1`, and `0 < βF`. -/
theorem condExp_primalGap_step_ae_le {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (hα : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hstep_w : alg.ηw * primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α ≤ 1)
    {βF : ℝ} (hβF : 0 < βF) (k : ℕ) :
    μ[fun ω ↦ primalGap L₁ L₂ alg.α (alg.lam (k + 1) ω) (alg.w (k + 1) ω) | ℱ k] ≤ᵐ[μ]
      fun ω ↦
        (1 - alg.ηw * (μ₂ * alg.α) / (2 * (J : ℝ)) +
            alg.ηLam * βF * (2 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α))) *
          primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) +
        (alg.ηLam / (2 * βF) +
            primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α / 2 * alg.ηLam ^ 2) *
          ‖alg.lamTrueGrad k ω‖ ^ 2 +
        primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α / 2 * alg.ηLam ^ 2 *
          ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) +
        primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α / 2 * (alg.ηw ^ 2 / (J : ℝ)) *
          ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) := by
  have hsm := hasLipschitzGrad_prodEval_primalGap h hα
  set LF := primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α
  let zk : Ω → WithLp 2 (H₁ × H₂) := fun ω ↦ WithLp.toLp 2 (alg.lam k ω, alg.w k ω)
  let g₁ : H₁ → H₂ → H₁ := fun l w ↦ gradFst L₁ l w - gradFst L₁ l (penalizedOpt L₁ L₂ alg.α l) +
    alg.α • (gradFst L₂ l w - gradFst L₂ l (penalizedOpt L₁ L₂ alg.α l))
  let fx : Ω → H₁ := fun ω ↦ g₁ (alg.lam k ω) (alg.w k ω)
  let fw : Ω → H₂ := fun ω ↦ alg.wTrueGrad k ω
  have hzk_meas : StronglyMeasurable[ℱ k] zk :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H₁ H₂).symm.continuous.comp_stronglyMeasurable
      ((alg.lam_adapted k).prodMk (alg.w_adapted k))
  have hfx_eq : fx = ⇑(fstLp H₁ H₂) ∘ fun ω ↦ WithLp.toLp 2 (g₁ (zk ω).fst (zk ω).snd,
      gradSnd L₁ (zk ω).fst (zk ω).snd + alg.α • gradSnd L₂ (zk ω).fst (zk ω).snd) := by
    ext ω; simp [zk, fx, fstLp_apply]
  have hfx_lp : MemLp fx 2 μ := hfx_eq ▸ (fstLp H₁ H₂).comp_memLp'
    (memLp_comp_lip_conv hsm (memLp_toLp_prod (alg.lam_memLp k) (alg.w_memLp k)))
  have hfx_meas : AEStronglyMeasurable[ℱ k] fx μ := hfx_eq ▸
    ((fstLp H₁ H₂).continuous.comp_stronglyMeasurable
      (hsm.continuous_grad.comp_stronglyMeasurable hzk_meas)).aestronglyMeasurable
  have hgap_meas : StronglyMeasurable[ℱ k]
      (fun ω ↦ primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω)) := by
    simpa only [zk, prodEval_toLp] using hsm.continuous.comp_stronglyMeasurable hzk_meas
  have hls_lp := alg.lamStochGrad_memLp k
  have hw_upd_lp := (alg.w_memLp (k + 1)).sub (alg.w_memLp k)
  let t₀ : Ω → ℝ := fun ω ↦ primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω)
  let t₁ : Ω → ℝ := (-alg.ηLam) • fun ω ↦ ⟪fx ω, alg.lamStochGrad k ω⟫
  let t₂ : Ω → ℝ := fun ω ↦ ⟪fw ω, alg.w (k + 1) ω - alg.w k ω⟫
  let t₃ : Ω → ℝ := (LF / 2 * alg.ηLam ^ 2) • fun ω ↦ ‖alg.lamStochGrad k ω‖ ^ 2
  let t₄ : Ω → ℝ := (LF / 2) • fun ω ↦ ‖alg.w (k + 1) ω - alg.w k ω‖ ^ 2
  have i₀ := alg.primalGap_integrable h hα k
  have i₁ := (integrable_inner_conv hfx_lp hls_lp).smul (-alg.ηLam)
  have i₂ := integrable_inner_conv (alg.wTrueGrad_memLp k) hw_upd_lp
  have i₃ := hls_lp.norm.integrable_sq.smul (LF / 2 * alg.ηLam ^ 2)
  have i₄ := hw_upd_lp.norm.integrable_sq.smul (LF / 2)
  have hmono := condExp_mono (m := ℱ k) (alg.primalGap_integrable h hα (k + 1))
    ((((i₀.add i₁).add i₂).add i₃).add i₄) (Filter.Eventually.of_forall fun ω ↦ by
      have hub := hsm.apply_le_add_inner_add_div_norm_sq
        (WithLp.toLp 2 (alg.lam k ω, alg.w k ω))
        (WithLp.toLp 2 (alg.lam (k + 1) ω, alg.w (k + 1) ω))
      have hl : alg.lam (k + 1) ω - alg.lam k ω = -(alg.ηLam • alg.lamStochGrad k ω) := by
        rw [alg.lam_step k ω, ← alg.lamStochGrad_def]; abel
      have hin : ⟪WithLp.toLp 2 (fx ω, fw ω), WithLp.toLp 2 (alg.lam (k + 1) ω,
          alg.w (k + 1) ω) - WithLp.toLp 2 (alg.lam k ω, alg.w k ω)⟫ = t₁ ω + t₂ ω := by
        rw [WithLp.prod_inner_apply]
        change ⟪fx ω, alg.lam (k + 1) ω - alg.lam k ω⟫ + ⟪fw ω, alg.w (k + 1) ω - alg.w k ω⟫ = _
        rw [hl, inner_neg_right, real_inner_smul_right]
        simp only [t₁, t₂, Pi.smul_apply, smul_eq_mul]; ring
      have hnm : LF / 2 * ‖WithLp.toLp 2 (alg.lam (k + 1) ω, alg.w (k + 1) ω) -
          WithLp.toLp 2 (alg.lam k ω, alg.w k ω)‖ ^ 2 = t₃ ω + t₄ ω := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change LF / 2 * (‖alg.lam (k + 1) ω - alg.lam k ω‖ ^ 2 +
          ‖alg.w (k + 1) ω - alg.w k ω‖ ^ 2) = _
        rw [hl, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        simp only [t₃, t₄, Pi.smul_apply, smul_eq_mul]; ring
      simp only [prodEval_toLp, WithLp.toLp_fst, WithLp.toLp_snd] at hub
      have hfw := alg.wTrueGrad_def k ω
      rw [← hfw] at hub
      change primalGap L₁ L₂ alg.α (alg.lam (k + 1) ω) (alg.w (k + 1) ω) ≤
          t₀ ω + ⟪WithLp.toLp 2 (fx ω, fw ω), WithLp.toLp 2 (alg.lam (k + 1) ω, alg.w (k + 1) ω) -
            WithLp.toLp 2 (alg.lam k ω, alg.w k ω)⟫ + LF / 2 * ‖WithLp.toLp 2 (alg.lam (k + 1) ω,
            alg.w (k + 1) ω) - WithLp.toLp 2 (alg.lam k ω, alg.w k ω)‖ ^ 2 at hub
      change primalGap L₁ L₂ alg.α (alg.lam (k + 1) ω) (alg.w (k + 1) ω) ≤
        (((t₀ ω + t₁ ω) + t₂ ω) + t₃ ω) + t₄ ω; linarith)
  filter_upwards [hmono, condExp_add (((i₀.add i₁).add i₂).add i₃) i₄ (ℱ k),
    condExp_add ((i₀.add i₁).add i₂) i₃ (ℱ k), condExp_add (i₀.add i₁) i₂ (ℱ k),
    condExp_add i₀ i₁ (ℱ k),
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) hgap_meas i₀),
    alg.condExp_neg_inner_lamStochGrad hfx_meas hfx_lp,
    alg.condExp_wUpdate_inner_ae_eq k (alg.wTrueGrad_aestronglyMeasurable k)
      (alg.wTrueGrad_memLp k),
    alg.condExp_mul_lamStochGrad_sq (c := LF / 2 * alg.ηLam ^ 2)
      (mul_nonneg (div_nonneg hsm.nonneg zero_le_two) (sq_nonneg _)) k,
    condExp_smul (μ := μ) (LF / 2) (fun ω ↦ ‖alg.w (k + 1) ω - alg.w k ω‖ ^ 2) (ℱ k),
    alg.condExp_norm_wUpdate_sq_ae_le k]
    with ω hce h₄ h₃ h₂ h₁ hω₀ hω₁ hω₂ hω₃ hω_sm₄ hω_wvar
  have hsum := hce.trans_eq
    (by rw [h₄, Pi.add_apply, h₃, Pi.add_apply, h₂, Pi.add_apply, h₁, Pi.add_apply])
  have ht₂_ce : μ[t₂ | ℱ k] ω = -(alg.ηw / (J : ℝ)) * ‖fw ω‖ ^ 2 := by
    have h2 : μ[t₂ | ℱ k] ω = -(alg.ηw / (J : ℝ)) * ⟪fw ω, fw ω⟫ := hω₂
    rw [h2, real_inner_self_eq_norm_sq]
  have ht₃_ce : μ[t₃ | ℱ k] ω ≤ (LF / 2 * alg.ηLam ^ 2) *
      ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) + ‖alg.lamTrueGrad k ω‖ ^ 2) := hω₃
  have ht₄_ce : μ[t₄ | ℱ k] ω ≤ (LF / 2) * ((alg.ηw ^ 2 / (J : ℝ)) *
      ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) + ‖fw ω‖ ^ 2)) := by
    simp only [t₄, Pi.smul_apply, smul_eq_mul] at hω_sm₄ ⊢
    exact hω_sm₄ ▸ mul_le_mul_of_nonneg_left hω_wvar (by positivity [hsm.nonneg])
  have hyoung : (-alg.ηLam) * ⟪fx ω, alg.lamTrueGrad k ω⟫ ≤
      alg.ηLam * βF * (2 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α)) * t₀ ω +
        (alg.ηLam / (2 * βF)) * ‖alg.lamTrueGrad k ω‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (neg_inner_le_young (fx ω) (alg.lamTrueGrad k ω) hβF)
      alg.hηLam
    have h2 := mul_le_mul_of_nonneg_left (norm_gradFst_primalGap_le h hα (alg.lam k ω) (alg.w k ω))
      (mul_nonneg alg.hηLam (half_pos hβF).le)
    change _ ≤ _ * (_ * t₀ ω) at h2
    linarith [show (-alg.ηLam) * ⟪fx ω, alg.lamTrueGrad k ω⟫ =
        alg.ηLam * -⟪fx ω, alg.lamTrueGrad k ω⟫ by ring,
      show alg.ηLam * (βF / 2 * ‖fx ω‖ ^ 2 + 1 / (2 * βF) * ‖alg.lamTrueGrad k ω‖ ^ 2) =
        alg.ηLam * (βF / 2) * ‖fx ω‖ ^ 2 + (alg.ηLam / (2 * βF)) * ‖alg.lamTrueGrad k ω‖ ^ 2
        by ring,
      show alg.ηLam * (βF / 2) * (4 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α) * t₀ ω) =
        alg.ηLam * βF * (2 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α)) * t₀ ω by ring]
  have hw_desc : -(alg.ηw / (J : ℝ)) * ‖fw ω‖ ^ 2 +
      (LF / 2) * ((alg.ηw ^ 2 / (J : ℝ)) * ‖fw ω‖ ^ 2) ≤
      -(alg.ηw * (μ₂ * alg.α) / (2 * (J : ℝ))) * t₀ ω := by
    have hm := mul_le_mul_of_nonneg_left (show -1 + (alg.ηw * LF) / 2 ≤ -1 / 2 by linarith)
      (div_nonneg alg.hηw (Nat.cast_nonneg J))
    have h1 := mul_le_mul_of_nonneg_right (show -(alg.ηw / (J : ℝ)) +
        (LF / 2) * (alg.ηw ^ 2 / (J : ℝ)) ≤ -(alg.ηw / (2 * (J : ℝ))) by
      linarith [show (alg.ηw / (J : ℝ)) * (-1 + (alg.ηw * LF) / 2) =
          -(alg.ηw / (J : ℝ)) + (LF / 2) * (alg.ηw ^ 2 / (J : ℝ)) by ring,
        show (alg.ηw / (J : ℝ)) * (-1 / 2) = -(alg.ηw / (2 * (J : ℝ))) by ring]) (sq_nonneg ‖fw ω‖)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_primalGap_le_norm_wGrad_sq h hα (alg.lam k ω) (alg.w k ω))
      (div_nonneg alg.hηw (mul_nonneg zero_le_two (Nat.cast_nonneg J)))
    simp only [← alg.wTrueGrad_def] at h2
    linarith [show (alg.ηw / (2 * (J : ℝ))) * ((μ₂ * alg.α) * t₀ ω) =
        (alg.ηw * (μ₂ * alg.α) / (2 * (J : ℝ))) * t₀ ω by ring]
  have ht₀_ce : μ[t₀ | ℱ k] ω = t₀ ω := hω₀
  have ht₁_ce : μ[t₁ | ℱ k] ω = (-alg.ηLam) * ⟪fx ω, alg.lamTrueGrad k ω⟫ := hω₁
  change μ[fun ω' ↦ primalGap L₁ L₂ alg.α (alg.lam (k + 1) ω') (alg.w (k + 1) ω') | ℱ k] ω ≤
      μ[t₀ | ℱ k] ω + μ[t₁ | ℱ k] ω + μ[t₂ | ℱ k] ω + μ[t₃ | ℱ k] ω + μ[t₄ | ℱ k] ω at hsum
  rw [ht₀_ce, ht₁_ce, ht₂_ce] at hsum; linarith

/-- One-step conditional expectation descent bound for `minimaxReducedObj` (`Γ^α`) along
`ScaleBiOIterate` for `2 * ℓ₁₁ / μ₂ < alg.α`. -/
theorem condExp_minimaxReducedObj_step_ae_le {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (hα : 2 * ℓ₁₁ / μ₂ < alg.α) (k : ℕ) :
    μ[fun ω ↦ minimaxReducedObj L₁ L₂ alg.α (alg.lam (k + 1) ω) | ℱ k] ≤ᵐ[μ]
      fun ω ↦
        minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω) -
          (alg.ηLam / 2) * ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ ^ 2 -
          (alg.ηLam / 2) * (1 - smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ * alg.ηLam) *
            ‖alg.lamTrueGrad k ω‖ ^ 2 +
          alg.ηLam * (4 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α)) *
            primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) +
          alg.ηLam * (2 * alg.α ^ 2 * ℓ₂₁ ^ 2 / μ₂) * auxGap L₂ (alg.lam k ω) (alg.u k ω) +
          smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / 2 * alg.ηLam ^ 2 *
            ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) := by
  have hsm := hasLipschitzGrad_minimaxReducedObj h hα
  set LΓ := smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂
  let gΓ : Ω → H₁ := fun ω ↦ gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)
  have hgΓ_lp := memLp_comp_lip_conv hsm (alg.lam_memLp k)
  have hls_lp := alg.lamStochGrad_memLp k
  let t₀ : Ω → ℝ := fun ω ↦ minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω)
  let t₁ : Ω → ℝ := (-alg.ηLam) • fun ω ↦ ⟪gΓ ω, alg.lamStochGrad k ω⟫
  let t₂ : Ω → ℝ := (LΓ / 2 * alg.ηLam ^ 2) • fun ω ↦ ‖alg.lamStochGrad k ω‖ ^ 2
  have i₀ := alg.minimaxReducedObj_integrable h hα k
  have i₁ := (integrable_inner_conv hgΓ_lp hls_lp).smul (-alg.ηLam)
  have i₂ := hls_lp.norm.integrable_sq.smul (LΓ / 2 * alg.ηLam ^ 2)
  have hmono := condExp_mono (m := ℱ k) (alg.minimaxReducedObj_integrable h hα (k + 1))
    ((i₀.add i₁).add i₂) (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [alg.lam_step k ω, ← alg.lamStochGrad_def]
      exact (hsm.apply_sub_smul_le (alg.lam k ω) (alg.lamStochGrad k ω) alg.ηLam).trans_eq
        (by ring))
  filter_upwards [hmono, condExp_add (i₀.add i₁) i₂ (ℱ k), condExp_add i₀ i₁ (ℱ k),
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k)
      (hsm.continuous.comp_stronglyMeasurable (alg.lam_adapted k)) i₀),
    alg.condExp_neg_inner_lamStochGrad
      (hsm.continuous_grad.comp_stronglyMeasurable (alg.lam_adapted k)).aestronglyMeasurable
      hgΓ_lp,
    alg.condExp_mul_lamStochGrad_sq (c := LΓ / 2 * alg.ηLam ^ 2)
      (mul_nonneg (div_nonneg (smoothnessConstantGamma_nonneg h) zero_le_two) (sq_nonneg _)) k]
    with ω hmono h₂ h₁ hω₀ hω₁ hω₂
  have ht₂_ce : μ[t₂ | ℱ k] ω ≤ (LΓ / 2 * alg.ηLam ^ 2) *
      ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) + ‖alg.lamTrueGrad k ω‖ ^ 2) := hω₂
  have hce' : μ[fun ω' ↦ minimaxReducedObj L₁ L₂ alg.α (alg.lam (k + 1) ω') | ℱ k] ω ≤
      μ[t₀ | ℱ k] ω + μ[t₁ | ℱ k] ω + μ[t₂ | ℱ k] ω :=
    hmono.trans_eq (by rw [h₂, Pi.add_apply, h₁]; rfl)
  have hpol : (-alg.ηLam) * ⟪gΓ ω, alg.lamTrueGrad k ω⟫ =
      (alg.ηLam / 2) * (-‖gΓ ω‖ ^ 2 - ‖alg.lamTrueGrad k ω‖ ^ 2 +
        ‖alg.lamTrueGrad k ω - gΓ ω‖ ^ 2) := by
    have hsq := norm_sub_sq_real (alg.lamTrueGrad k ω) (gΓ ω); rw [real_inner_comm] at hsq
    rw [show (-alg.ηLam) * ⟪gΓ ω, alg.lamTrueGrad k ω⟫ = alg.ηLam * (-⟪gΓ ω, alg.lamTrueGrad k ω⟫)
      by ring, show -⟪gΓ ω, alg.lamTrueGrad k ω⟫ =
        (-‖gΓ ω‖ ^ 2 - ‖alg.lamTrueGrad k ω‖ ^ 2 + ‖alg.lamTrueGrad k ω - gΓ ω‖ ^ 2) / 2 by
      linarith]; ring
  have hm_mul := mul_le_mul_of_nonneg_left
    (norm_outerGrad_mismatch_sq_le h hα (alg.lam k ω) (alg.w k ω) (alg.u k ω))
    (div_nonneg alg.hηLam zero_le_two)
  rw [← alg.lamTrueGrad_def k ω, ← gradient_minimaxReducedObj_eq h hα (alg.lam k ω)] at hm_mul
  change (alg.ηLam / 2) * ‖alg.lamTrueGrad k ω - gΓ ω‖ ^ 2 ≤ _ at hm_mul
  rw [hω₀, hω₁] at hce'
  change _ ≤ _ + (-alg.ηLam) * ⟪gΓ ω, alg.lamTrueGrad k ω⟫ + _ at hce'
  have hm_eq : (alg.ηLam / 2) * ‖alg.lamTrueGrad k ω - gΓ ω‖ ^ 2 ≤
      alg.ηLam * (4 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α)) *
        primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) +
      alg.ηLam * (2 * alg.α ^ 2 * ℓ₂₁ ^ 2 / μ₂) * auxGap L₂ (alg.lam k ω) (alg.u k ω) :=
    hm_mul.trans_eq (by ring)
  linarith [show (alg.ηLam / 2) * (-‖gΓ ω‖ ^ 2 - ‖alg.lamTrueGrad k ω‖ ^ 2 +
        ‖alg.lamTrueGrad k ω - gΓ ω‖ ^ 2) =
      -(alg.ηLam / 2) * ‖gΓ ω‖ ^ 2 - (alg.ηLam / 2) * ‖alg.lamTrueGrad k ω‖ ^ 2 +
        (alg.ηLam / 2) * ‖alg.lamTrueGrad k ω - gΓ ω‖ ^ 2 by ring,
    show (LΓ / 2 * alg.ηLam ^ 2) * ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) +
          ‖alg.lamTrueGrad k ω‖ ^ 2) - (alg.ηLam / 2) * ‖alg.lamTrueGrad k ω‖ ^ 2 =
      -((alg.ηLam / 2) * (1 - LΓ * alg.ηLam) * ‖alg.lamTrueGrad k ω‖ ^ 2) +
        LΓ / 2 * alg.ηLam ^ 2 * ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) by ring]

end ScaleBiOIterate

end ConditionalStepBounds

section LyapunovAndParametric

/-- Lyapunov weight on the auxiliary inner gap `auxGap`:
`4 * J * (ηLam / ηu) * α * ((ℓ₂₁ / μ₂) ^ 2 + 1)`. -/
def lyapWeightG (J : ℕ) (ℓ₂₁ μ₂ ηLam ηu α : ℝ) : ℝ :=
  4 * (J : ℝ) * (ηLam / ηu) * α * ((ℓ₂₁ / μ₂) ^ 2 + 1)

/-- Defining formula for `lyapWeightG`. -/
theorem lyapWeightG_def (J : ℕ) (ℓ₂₁ μ₂ ηLam ηu α : ℝ) :
    lyapWeightG J ℓ₂₁ μ₂ ηLam ηu α =
      4 * (J : ℝ) * (ηLam / ηu) * α * ((ℓ₂₁ / μ₂) ^ 2 + 1) := by rfl

/-- Lyapunov weight on the primal inner gap `primalGap`:
`16 * J * (ηLam / ηw) * (((ℓ₁₁ + α * ℓ₂₁) / (μ₂ * α)) ^ 2 + 1)`. -/
def lyapWeightF (J : ℕ) (ℓ₁₁ ℓ₂₁ μ₂ ηLam ηw α : ℝ) : ℝ :=
  16 * (J : ℝ) * (ηLam / ηw) * (((ℓ₁₁ + α * ℓ₂₁) / (μ₂ * α)) ^ 2 + 1)

/-- Defining formula for `lyapWeightF`. -/
theorem lyapWeightF_def (J : ℕ) (ℓ₁₁ ℓ₂₁ μ₂ ηLam ηw α : ℝ) :
    lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ ηLam ηw α =
      16 * (J : ℝ) * (ηLam / ηw) * (((ℓ₁₁ + α * ℓ₂₁) / (μ₂ * α)) ^ 2 + 1) := by rfl

private lemma lyapWeightG_le {J : ℕ} {ℓ₂₁ μ₂ ηLam ηu α : ℝ} (hηu : 0 < ηu) (hα : 0 ≤ α)
    (hratio : 6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) * ηLam ≤ ηu) :
    lyapWeightG J ℓ₂₁ μ₂ ηLam ηu α ≤ 2 / 3 * α :=
  le_of_mul_le_mul_right (by
    rw [lyapWeightG_def]
    calc 4 * (J : ℝ) * (ηLam / ηu) * α * ((ℓ₂₁ / μ₂) ^ 2 + 1) * ηu
        = 4 * (J : ℝ) * ηLam * α * ((ℓ₂₁ / μ₂) ^ 2 + 1) := by field_simp [hηu.ne']
      _ ≤ 2 / 3 * α * ηu := by nlinarith) hηu

private lemma lyapWeightF_le {J : ℕ} {ℓ₁₁ ℓ₂₁ μ₂ ηLam ηw α : ℝ} (hηw : 0 < ηw)
    (hratio : 32 * (J : ℝ) * (((ℓ₁₁ + α * ℓ₂₁) / (μ₂ * α)) ^ 2 + 1) * ηLam ≤ ηw) :
    lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ ηLam ηw α ≤ 1 / 2 :=
  le_of_mul_le_mul_right (by
    rw [lyapWeightF_def]
    calc 16 * (J : ℝ) * (ηLam / ηw) * (((ℓ₁₁ + α * ℓ₂₁) / (μ₂ * α)) ^ 2 + 1) * ηw
        = 16 * (J : ℝ) * (((ℓ₁₁ + α * ℓ₂₁) / (μ₂ * α)) ^ 2 + 1) * ηLam := by
          field_simp [hηw.ne']
      _ ≤ 1 / 2 * ηw := by linarith) hηw

private lemma lyap_G_cancel {J : ℕ} {ℓ₂₁ μ₂ ηLam ηu α : ℝ}
    (hJ : 0 < (J : ℝ)) (hμ₂ : 0 < μ₂) (hηLam : 0 ≤ ηLam) (hηu : 0 < ηu) (hα : 0 ≤ α)
    (hratio : 6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) * ηLam ≤ ηu) :
    let wG := lyapWeightG J ℓ₂₁ μ₂ ηLam ηu α
    ηLam * (2 * α ^ 2 * ℓ₂₁ ^ 2 / μ₂) +
        wG * (1 - α * ηu * μ₂ / (J : ℝ) + ηLam * (4 * wG) * (ℓ₂₁ ^ 2 / μ₂)) ≤ wG := by
  intro wG
  have hwG_nn : 0 ≤ wG := by rw [show wG = lyapWeightG .. from rfl, lyapWeightG_def]; positivity
  have hwG_le := lyapWeightG_le hηu hα hratio
  have hsub : wG * (α * ηu * μ₂ / (J : ℝ)) =
      4 * ηLam * α ^ 2 * (ℓ₂₁ ^ 2 / μ₂) + 4 * ηLam * α ^ 2 * μ₂ := by
    rw [show wG = lyapWeightG .. from rfl, lyapWeightG_def]; field_simp [hηu.ne', hJ.ne', hμ₂.ne']
  have hquad : wG * (ηLam * (4 * wG) * (ℓ₂₁ ^ 2 / μ₂)) ≤ 2 * ηLam * α ^ 2 * (ℓ₂₁ ^ 2 / μ₂) :=
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg α] : 4 * wG ^ 2 ≤ 2 * α ^ 2)
      (mul_nonneg hηLam (div_nonneg (sq_nonneg ℓ₂₁) hμ₂.le))).trans_eq' (by ring) |>.trans_eq
      (by ring)
  have hnn : 0 ≤ 4 * ηLam * α ^ 2 * μ₂ := by positivity [hμ₂.le]
  linarith [show ηLam * (2 * α ^ 2 * ℓ₂₁ ^ 2 / μ₂) = 2 * ηLam * α ^ 2 * (ℓ₂₁ ^ 2 / μ₂) by ring,
    show wG * (1 - α * ηu * μ₂ / (J : ℝ) + ηLam * (4 * wG) * (ℓ₂₁ ^ 2 / μ₂)) =
      wG - wG * (α * ηu * μ₂ / (J : ℝ)) + wG * (ηLam * (4 * wG) * (ℓ₂₁ ^ 2 / μ₂)) by ring]

private lemma lyap_F_cancel {J : ℕ} {ℓ₁₁ ℓ₂₁ μ₂ ηLam ηw α : ℝ}
    (hJ : 0 < (J : ℝ)) (hμ₂ : 0 < μ₂) (hηLam : 0 ≤ ηLam) (hηw : 0 < ηw) (hα : 0 < α)
    (hratio : 32 * (J : ℝ) * (((ℓ₁₁ + α * ℓ₂₁) / (μ₂ * α)) ^ 2 + 1) * ηLam ≤ ηw) :
    let wF := lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ ηLam ηw α
    ηLam * (4 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) +
        wF * (1 - ηw * (μ₂ * α) / (2 * (J : ℝ)) +
          ηLam * (4 * wF) * (2 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α))) ≤ wF := by
  intro wF
  have hwF_nn : 0 ≤ wF := by rw [show wF = lyapWeightF .. from rfl, lyapWeightF_def]; positivity
  have hwF_le := lyapWeightF_le hηw hratio
  have hsub : wF * (ηw * (μ₂ * α) / (2 * (J : ℝ))) =
      8 * ηLam * ((ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) + 8 * ηLam * (μ₂ * α) := by
    rw [show wF = lyapWeightF .. from rfl, lyapWeightF_def]
    field_simp [hηw.ne', hJ.ne', hμ₂.ne', hα.ne']; ring
  have hquad : wF * (ηLam * (4 * wF) * (2 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α))) ≤
      4 * ηLam * ((ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) :=
    (mul_le_mul_of_nonneg_right (by nlinarith : 8 * wF ^ 2 ≤ 4)
      (mul_nonneg hηLam (div_nonneg (sq_nonneg (ℓ₁₁ + α * ℓ₂₁)) (mul_pos hμ₂ hα).le))).trans_eq'
      (by ring) |>.trans_eq (by ring)
  have hnn : 0 ≤ 8 * ηLam * (μ₂ * α) := by positivity [hμ₂.le]
  linarith [show ηLam * (4 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) =
      4 * ηLam * ((ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α)) by ring,
    show wF * (1 - ηw * (μ₂ * α) / (2 * (J : ℝ)) +
        ηLam * (4 * wF) * (2 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α))) =
      wF - wF * (ηw * (μ₂ * α) / (2 * (J : ℝ))) +
        wF * (ηLam * (4 * wF) * (2 * (ℓ₁₁ + α * ℓ₂₁) ^ 2 / (μ₂ * α))) by ring]

namespace ScaleBiOIterate

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ} {J B : ℕ} {Bu Bw : Fin J → Type*}
  [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
  [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]
  (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)

/-- Combined Lyapunov potential at step `k`: reduced suboptimality plus weighted auxiliary and
primal inner optimality gaps. -/
def lyapunovPotential (ℓ₁₁ ℓ₂₁ μ₂ : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω) - ⨅ l : H₁, minimaxReducedObj L₁ L₂ alg.α l) +
    lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α * auxGap L₂ (alg.lam k ω) (alg.u k ω) +
    lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
      primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω)

/-- Defining formula for `ScaleBiOIterate.lyapunovPotential`. -/
theorem lyapunovPotential_def (ℓ₁₁ ℓ₂₁ μ₂ : ℝ) (k : ℕ) (ω : Ω) :
    alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ k ω =
      (minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω) - ⨅ l : H₁, minimaxReducedObj L₁ L₂ alg.α l) +
        lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α * auxGap L₂ (alg.lam k ω) (alg.u k ω) +
        lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
          primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) := by rfl

/-- Pointwise nonnegativity of `lyapunovPotential` under `ScaleBiOAssumptions` and
`BilevelBoundedBelow`. -/
theorem lyapunovPotential_nonneg {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (hbdd : BilevelBoundedBelow L₁ L₂) (hα : 2 * ℓ₁₁ / μ₂ < alg.α) (k : ℕ) (ω : Ω) :
    0 ≤ alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ k ω := by
  have hgam := sub_nonneg.2
    (ciInf_le (bddBelow_minimaxReducedObj_of_bilevelBoundedBelow h hbdd hα) (alg.lam k ω))
  have hwG : 0 ≤ lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α := by
    rw [lyapWeightG_def]; positivity [alg.hηLam, alg.hηu, alg.hα]
  have hwF : 0 ≤ lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α := by
    rw [lyapWeightF_def]; positivity [alg.hηLam, alg.hηw]
  have hg := mul_nonneg hwG (auxGap_nonneg h (alg.lam k ω) (alg.u k ω))
  have hf := mul_nonneg hwF (primalGap_nonneg h hα (alg.lam k ω) (alg.w k ω))
  rw [lyapunovPotential_def]; linarith

/-- Integrability of `lyapunovPotential` at step `k`. -/
theorem lyapunovPotential_integrable {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (hα : 2 * ℓ₁₁ / μ₂ < alg.α) (k : ℕ) :
    Integrable (alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ k) μ :=
  (((alg.minimaxReducedObj_integrable h hα k).sub (integrable_const _)).add
    ((alg.auxGap_integrable h k).const_mul _)).add
    ((alg.primalGap_integrable h hα k).const_mul _)

private lemma integral_lyapunovPotential_eq {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (hα : 2 * ℓ₁₁ / μ₂ < alg.α) (k : ℕ) :
    ∫ ω, alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ k ω ∂μ =
      (∫ ω, minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω) ∂μ -
        ⨅ l : H₁, minimaxReducedObj L₁ L₂ alg.α l) +
      lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α * ∫ ω, auxGap L₂ (alg.lam k ω) (alg.u k ω) ∂μ +
      lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
        ∫ ω, primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) ∂μ := by
  let c0 := ⨅ l : H₁, minimaxReducedObj L₁ L₂ alg.α l
  have h1 := alg.minimaxReducedObj_integrable h hα k
  have h1c : Integrable (fun ω ↦ minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω) - c0) μ :=
    h1.sub (integrable_const c0)
  have h2w := (alg.auxGap_integrable h k).const_mul (lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α)
  have h3w := (alg.primalGap_integrable h hα k).const_mul
    (lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α)
  simp only [lyapunovPotential_def]
  rw [integral_add (h1c.fun_add h2w) h3w, integral_add h1c h2w,
    integral_sub h1 (integrable_const c0), integral_const_mul, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul]

private lemma integral_inner_step_le {f_s f_k t : Ω → ℝ} {a b c d : ℝ} {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (hf_k : Integrable f_k μ) (ht : Integrable t μ)
    (hce : μ[f_s | m] ≤ᵐ[μ] fun ω ↦ a * f_k ω + b * t ω + c + d) :
    ∫ ω, f_s ω ∂μ ≤ a * ∫ ω, f_k ω ∂μ + b * ∫ ω, t ω ∂μ + c + d := by
  have ha := hf_k.const_mul a; have hb := ht.const_mul b
  have hc := integrable_const c (μ := μ); have hd := integrable_const d (μ := μ)
  have h1 := integral_mono_ae integrable_condExp (((ha.fun_add hb).fun_add hc).fun_add hd) hce
  rw [integral_condExp hm, integral_add ((ha.fun_add hb).fun_add hc) hd,
    integral_add (ha.fun_add hb) hc, integral_add ha hb, integral_const_mul, integral_const_mul,
    integral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul] at h1
  exact h1

/-- One-step expectation Lyapunov contraction under explicit step-size stability hypotheses. -/
theorem integral_lyapunovPotential_succ_le {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (hηu : 0 < alg.ηu) (hηw : 0 < alg.ηw) (hηLam : 0 < alg.ηLam)
    (hα : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hstep_u : alg.α * alg.ηu * auxGapSmoothConst ℓ₂₁ μ₂ ≤ 1)
    (hstep_w : alg.ηw * primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α ≤ 1)
    (hratio_u : 6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) * alg.ηLam ≤ alg.ηu)
    (hratio_w : 32 * (J : ℝ) * (((ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α)) ^ 2 + 1) * alg.ηLam ≤
      alg.ηw)
    (hstep_lam : (smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ +
        lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α * auxGapSmoothConst ℓ₂₁ μ₂ +
        lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
          primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α) * alg.ηLam ≤ 1 / 2)
    (k : ℕ) :
    ∫ ω, alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ (k + 1) ω ∂μ +
        (alg.ηLam / 2) * ∫ ω, ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      ∫ ω, alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ k ω ∂μ +
        ((smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ +
            lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α * auxGapSmoothConst ℓ₂₁ μ₂ +
            lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
              primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α) / 2 * alg.ηLam ^ 2 *
          ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) +
        lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α *
          (auxGapSmoothConst ℓ₂₁ μ₂ / 2 * (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) *
            (alg.σ₂ ^ 2 / (B : ℝ))) +
        lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
          (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α / 2 * (alg.ηw ^ 2 / (J : ℝ)) *
            ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)))) := by
  have hαpos : 0 < alg.α := (div_nonneg (mul_nonneg zero_le_two h.hℓ₁₁) h.hμ₂.le).trans_lt hα
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.2 alg.hJ
  set wG := lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α
  set wF := lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α
  set LG := auxGapSmoothConst ℓ₂₁ μ₂
  set LF := primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α
  set LΓ := smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂
  have hwG_pos : 0 < wG := by rw [show wG = lyapWeightG .. from rfl, lyapWeightG_def]; positivity
  have hwF_pos : 0 < wF := by rw [show wF = lyapWeightF .. from rfl, lyapWeightF_def]; positivity
  have hgam_int := alg.minimaxReducedObj_integrable h hα k
  have hu_int := alg.auxGap_integrable h k
  have hw_int := alg.primalGap_integrable h hα k
  have hgΓ_lp := memLp_comp_lip_conv (hasLipschitzGrad_minimaxReducedObj h hα) (alg.lam_memLp k)
  have htrue_sq := (alg.lamTrueGrad_memLp k).norm.integrable_sq
  have hI_gam : ∫ ω, minimaxReducedObj L₁ L₂ alg.α (alg.lam (k + 1) ω) ∂μ ≤
      ∫ ω, minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω) ∂μ -
        (alg.ηLam / 2) * ∫ ω, ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ ^ 2 ∂μ -
        (alg.ηLam / 2) * (1 - LΓ * alg.ηLam) * ∫ ω, ‖alg.lamTrueGrad k ω‖ ^ 2 ∂μ +
        alg.ηLam * (4 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α)) *
          ∫ ω, primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) ∂μ +
        alg.ηLam * (2 * alg.α ^ 2 * ℓ₂₁ ^ 2 / μ₂) *
          ∫ ω, auxGap L₂ (alg.lam k ω) (alg.u k ω) ∂μ +
        LΓ / 2 * alg.ηLam ^ 2 * ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) := by
    let f₀ : Ω → ℝ := fun ω ↦ minimaxReducedObj L₁ L₂ alg.α (alg.lam k ω)
    let f₁ : Ω → ℝ := fun ω ↦
      alg.ηLam / 2 * ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ ^ 2
    let f₂ : Ω → ℝ := fun ω ↦ alg.ηLam / 2 * (1 - LΓ * alg.ηLam) * ‖alg.lamTrueGrad k ω‖ ^ 2
    let f₃ : Ω → ℝ := fun ω ↦ alg.ηLam * (4 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α)) *
      primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω)
    let f₄ : Ω → ℝ := fun ω ↦ alg.ηLam * (2 * alg.α ^ 2 * ℓ₂₁ ^ 2 / μ₂) *
      auxGap L₂ (alg.lam k ω) (alg.u k ω)
    have i₁ := hgΓ_lp.norm.integrable_sq.const_mul (alg.ηLam / 2)
    have i₂ := htrue_sq.const_mul (alg.ηLam / 2 * (1 - LΓ * alg.ηLam))
    have i₃ := hw_int.const_mul (alg.ηLam * (4 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α)))
    have i₄ := hu_int.const_mul (alg.ηLam * (2 * alg.α ^ 2 * ℓ₂₁ ^ 2 / μ₂))
    have i₅ := integrable_const (LΓ / 2 * alg.ηLam ^ 2 *
      ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ))) (μ := μ)
    have hs1 : Integrable (fun ω ↦ f₀ ω - f₁ ω) μ := hgam_int.sub i₁
    have hs2 : Integrable (fun ω ↦ (f₀ ω - f₁ ω) - f₂ ω) μ := hs1.sub i₂
    have h1 := integral_mono_ae integrable_condExp (((hs2.fun_add i₃).fun_add i₄).fun_add i₅)
      (alg.condExp_minimaxReducedObj_step_ae_le h hα k)
    rw [integral_condExp (ℱ.le k), integral_add ((hs2.fun_add i₃).fun_add i₄) i₅,
      integral_add (hs2.fun_add i₃) i₄, integral_add hs2 i₃, integral_sub hs1 i₂,
      integral_sub hgam_int i₁] at h1
    simpa only [f₀, f₁, f₂, f₃, f₄, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
      one_mul] using h1
  have hI_u := mul_le_mul_of_nonneg_left (integral_inner_step_le (μ := μ) (ℱ.le k) hu_int htrue_sq
    (alg.condExp_auxGap_step_ae_le h hstep_u (mul_pos (by norm_num : (0 : ℝ) < 4) hwG_pos) k))
    hwG_pos.le
  have hI_w := mul_le_mul_of_nonneg_left (integral_inner_step_le (μ := μ) (ℱ.le k) hw_int htrue_sq
    (alg.condExp_primalGap_step_ae_le h hα hstep_w
      (mul_pos (by norm_num : (0 : ℝ) < 4) hwF_pos) k)) hwF_pos.le
  have hG_cancel := lyap_G_cancel hJpos h.hμ₂ alg.hηLam hηu hαpos.le hratio_u
  have hF_cancel := lyap_F_cancel hJpos h.hμ₂ alg.hηLam hηw hαpos hratio_w
  have hlam_cancel : -(alg.ηLam / 2) * (1 - LΓ * alg.ηLam) +
      wG * (alg.ηLam / (2 * (4 * wG)) + LG / 2 * alg.ηLam ^ 2) +
      wF * (alg.ηLam / (2 * (4 * wF)) + LF / 2 * alg.ηLam ^ 2) ≤ 0 := by
    have hwg : wG * (alg.ηLam / (2 * (4 * wG))) = alg.ηLam / 8 := by field_simp [hwG_pos.ne']; ring
    have hwf : wF * (alg.ηLam / (2 * (4 * wF))) = alg.ηLam / 8 := by field_simp [hwF_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_right hstep_lam (half_pos hηLam).le]
  have hmG := mul_le_mul_of_nonneg_right hG_cancel
    (integral_nonneg (μ := μ) fun ω ↦ auxGap_nonneg h (alg.lam k ω) (alg.u k ω))
  have hmF := mul_le_mul_of_nonneg_right hF_cancel
    (integral_nonneg (μ := μ) fun ω ↦ primalGap_nonneg h hα (alg.lam k ω) (alg.w k ω))
  have hmT := mul_le_mul_of_nonneg_right hlam_cancel
    (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖alg.lamTrueGrad k ω‖)
  rw [alg.integral_lyapunovPotential_eq h hα (k + 1), alg.integral_lyapunovPotential_eq h hα k]
  linarith [hI_gam, hI_u, hI_w, hmG, hmF, hmT,
    show wG * ((LG / 2 * alg.ηLam ^ 2) * ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ))) +
        wF * ((LF / 2 * alg.ηLam ^ 2) * ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ))) +
        LΓ / 2 * alg.ηLam ^ 2 * ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) =
      (LΓ + wG * LG + wF * LF) / 2 * alg.ηLam ^ 2 *
        ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) by ring,
    show wG * ((1 - alg.α * alg.ηu * μ₂ / (J : ℝ) + alg.ηLam * (4 * wG) * (ℓ₂₁ ^ 2 / μ₂)) *
          ∫ ω, auxGap L₂ (alg.lam k ω) (alg.u k ω) ∂μ) =
        (wG * (1 - alg.α * alg.ηu * μ₂ / (J : ℝ) + alg.ηLam * (4 * wG) * (ℓ₂₁ ^ 2 / μ₂))) *
          ∫ ω, auxGap L₂ (alg.lam k ω) (alg.u k ω) ∂μ by ring,
    show wF * ((1 - alg.ηw * (μ₂ * alg.α) / (2 * (J : ℝ)) +
          alg.ηLam * (4 * wF) * (2 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α))) *
          ∫ ω, primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) ∂μ) =
        (wF * (1 - alg.ηw * (μ₂ * alg.α) / (2 * (J : ℝ)) +
          alg.ηLam * (4 * wF) * (2 * (ℓ₁₁ + alg.α * ℓ₂₁) ^ 2 / (μ₂ * alg.α)))) *
          ∫ ω, primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) ∂μ by ring,
    show wG * ((alg.ηLam / (2 * (4 * wG)) + LG / 2 * alg.ηLam ^ 2) *
          ∫ ω, ‖alg.lamTrueGrad k ω‖ ^ 2 ∂μ) +
        wF * ((alg.ηLam / (2 * (4 * wF)) + LF / 2 * alg.ηLam ^ 2) *
          ∫ ω, ‖alg.lamTrueGrad k ω‖ ^ 2 ∂μ) -
        alg.ηLam / 2 * (1 - LΓ * alg.ηLam) * ∫ ω, ‖alg.lamTrueGrad k ω‖ ^ 2 ∂μ =
      (-(alg.ηLam / 2) * (1 - LΓ * alg.ηLam) +
        wG * (alg.ηLam / (2 * (4 * wG)) + LG / 2 * alg.ηLam ^ 2) +
        wF * (alg.ηLam / (2 * (4 * wF)) + LF / 2 * alg.ηLam ^ 2)) *
        ∫ ω, ‖alg.lamTrueGrad k ω‖ ^ 2 ∂μ by ring]

end ScaleBiOIterate

private lemma sum_range_sub_le_init (Φ g : ℕ → ℝ) {c V : ℝ} (hc : 0 < c)
    (hstep : ∀ k, Φ (k + 1) + c * g k ≤ Φ k + V) {K : ℕ} (hΦK : 0 ≤ Φ K) (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, g k ≤ (1 / (c * (K : ℝ))) * Φ 0 + (1 / c) * V := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hsum : c * ∑ k ∈ Finset.range K, g k ≤ Φ 0 - Φ K + (K : ℝ) * V := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
      (by linarith [hstep k] : c * g k ≤ Φ k - Φ (k + 1) + V)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, show ∑ k ∈ Finset.range K, (Φ k - Φ (k + 1)) =
      Φ 0 - Φ K by simpa using Finset.sum_range_sub' Φ K, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at h1
    exact h1
  have hdiv := mul_le_mul_of_nonneg_left (show c * ∑ k ∈ Finset.range K, g k ≤ Φ 0 + (K : ℝ) * V
    by linarith) (inv_pos.2 (mul_pos hc hKpos)).le
  refine hdiv.trans' (le_of_eq (by field_simp [hc.ne', hKpos.ne'])) |>.trans_eq
    (by field_simp [hc.ne', hKpos.ne'])

/-- Continuity of the bilevel hypergradient `gradient (bilevelObj L₁ L₂)` under
`ScaleBiOAssumptions`. -/
theorem continuous_gradient_bilevelObj {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) :
    Continuous (fun l : H₁ ↦ gradient (bilevelObj L₁ L₂) l) := by
  rw [show (fun x : H₁ ↦ gradient (bilevelObj L₁ L₂) x) = fun x ↦
      gradFst L₁ x (lowerOpt L₂ x) - (hessFstSnd L₂ x (lowerOpt L₂ x))
        (Ring.inverse (hessSndSnd L₂ x (lowerOpt L₂ x)) (gradSnd L₁ x (lowerOpt L₂ x))) from
      funext fun x ↦ gradient_bilevelObj_eq h x]
  have hw : Continuous (lowerOpt L₂) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ℓ₂₁ / μ₂)) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg h.hℓ₂₁ h.hμ₂.le)] using
        norm_lowerOpt_sub_le h x y).continuous
  have hpair : Continuous (fun x : H₁ ↦ (x, lowerOpt L₂ x)) := continuous_id.prodMk hw
  have hg1 : Continuous (fun x : H₁ ↦ gradFst L₁ x (lowerOpt L₂ x)) :=
    continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp
      (g := fun p : H₁ × H₂ ↦ gradFst L₁ p.1 p.2) (f := fun x ↦ (x, lowerOpt L₂ x))
      (hasFDerivAt_gradFst_L₁ h x (lowerOpt L₂ x)).continuousAt hpair.continuousAt
  have hgs1 : Continuous (fun x : H₁ ↦ gradSnd L₁ x (lowerOpt L₂ x)) :=
    continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp
      (g := fun p : H₁ × H₂ ↦ gradSnd L₁ p.1 p.2) (f := fun x ↦ (x, lowerOpt L₂ x))
      (hasFDerivAt_gradSnd_L₁ h x (lowerOpt L₂ x)).continuousAt hpair.continuousAt
  have hnn : 0 ≤ ℓ₂₂ * (1 + ℓ₂₁ / μ₂) :=
    mul_nonneg h.hℓ₂₂ (add_nonneg zero_le_one (div_nonneg h.hℓ₂₁ h.hμ₂.le))
  have hK : Continuous (fun x : H₁ ↦ hessFstSnd L₂ x (lowerOpt L₂ x)) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ℓ₂₂ * (1 + ℓ₂₁ / μ₂))) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hnn] using ((norm_hessFstSnd_L₂_sub_le h x y
        (lowerOpt L₂ x) (lowerOpt L₂ y)).trans (mul_le_mul_of_nonneg_left
          ((norm_toLp_sub_toLp_le_add x y (lowerOpt L₂ x) (lowerOpt L₂ y)).trans
            (add_le_add le_rfl (norm_lowerOpt_sub_le h x y))) h.hℓ₂₂)).trans_eq
        (by ring)).continuous
  have hH : Continuous (fun x : H₁ ↦ hessSndSnd L₂ x (lowerOpt L₂ x)) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ℓ₂₂ * (1 + ℓ₂₁ / μ₂))) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hnn] using ((norm_hessSndSnd_L₂_sub_le h x y
        (lowerOpt L₂ x) (lowerOpt L₂ y)).trans (mul_le_mul_of_nonneg_left
          ((norm_toLp_sub_toLp_le_add x y (lowerOpt L₂ x) (lowerOpt L₂ y)).trans
            (add_le_add le_rfl (norm_lowerOpt_sub_le h x y))) h.hℓ₂₂)).trans_eq
        (by ring)).continuous
  have hinv : Continuous (fun x : H₁ ↦ Ring.inverse (hessSndSnd L₂ x (lowerOpt L₂ x))) :=
    continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp (g := Ring.inverse)
      (f := fun y ↦ hessSndSnd L₂ y (lowerOpt L₂ y))
      (NormedRing.inverse_continuousAt (ContinuousLinearMap.isUnit_of_coercive
        (hessSndSnd L₂ x (lowerOpt L₂ x)) h.hμ₂ (fun v ↦ by
          simpa [RCLike.re_to_real] using coercive_hessSndSnd_L₂ h x (lowerOpt L₂ x) v)).unit)
      hH.continuousAt
  exact hg1.sub (hK.clm_apply (hinv.clm_apply hgs1))

/-- **Master non-asymptotic parametric convergence theorem** for `ScaleBiOIterate`:
explicit ergodic expected squared bilevel hypergradient bound over `K ≥ 1` steps under general
step-size stability assumptions. -/
theorem bilevel_complexity_parametric
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ}
    {J B : ℕ} {Bu Bw : Fin J → Type*}
    [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
    [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (hbdd : BilevelBoundedBelow L₁ L₂)
    (hηu : 0 < alg.ηu) (hηw : 0 < alg.ηw) (hηLam : 0 < alg.ηLam)
    (hα : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hstep_u : alg.α * alg.ηu * auxGapSmoothConst ℓ₂₁ μ₂ ≤ 1)
    (hstep_w : alg.ηw * primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α ≤ 1)
    (hratio_u : 6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) * alg.ηLam ≤ alg.ηu)
    (hratio_w : 32 * (J : ℝ) * (((ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α)) ^ 2 + 1) * alg.ηLam ≤
      alg.ηw)
    (hstep_lam : (smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ +
        lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α * auxGapSmoothConst ℓ₂₁ μ₂ +
        lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
          primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α) * alg.ηLam ≤ 1 / 2)
    {K : ℕ} (hK : 1 ≤ K) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / alg.α) ^ 2 +
        (4 / (alg.ηLam * (K : ℝ))) * ∫ ω, alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ 0 ω ∂μ +
        2 * (smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ +
            lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α * auxGapSmoothConst ℓ₂₁ μ₂ +
            lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
              primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α) * alg.ηLam *
          ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) +
        (4 / alg.ηLam) * (lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α *
          (auxGapSmoothConst ℓ₂₁ μ₂ / 2 * (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) *
            (alg.σ₂ ^ 2 / (B : ℝ)))) +
        (4 / alg.ηLam) * (lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α *
          (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α / 2 * (alg.ηw ^ 2 / (J : ℝ)) *
            ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)))) := by
  have hαpos : 0 < alg.α := (div_nonneg (mul_nonneg zero_le_two h.hℓ₁₁) h.hμ₂.le).trans_lt hα
  have htel := sum_range_sub_le_init (fun k ↦ ∫ ω, alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ k ω ∂μ)
    (fun k ↦ ∫ ω, ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ ^ 2 ∂μ)
    (half_pos hηLam) (fun k ↦ alg.integral_lyapunovPotential_succ_le h hηu hηw hηLam hα
      hstep_u hstep_w hratio_u hratio_w hstep_lam k)
    (integral_nonneg (μ := μ) fun ω ↦ alg.lyapunovPotential_nonneg h hbdd hα K ω) hK
  have hpw : ∀ k, ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / alg.α) ^ 2 +
        2 * ∫ ω, ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ ^ 2 ∂μ := fun k ↦ by
    have hgΓ_lp := memLp_comp_lip_conv (hasLipschitzGrad_minimaxReducedObj h hα) (alg.lam_memLp k)
    have hdiff_le : ∀ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ≤
        2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / alg.α) ^ 2 +
          2 * ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ ^ 2 := fun ω ↦ by
      have htri : ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ≤
          hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / alg.α +
            ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ := by
        simpa only [sub_add_cancel] using (norm_add_le
          (gradient (bilevelObj L₁ L₂) (alg.lam k ω) -
            gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω))
          (gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω))).trans
          (add_le_add (norm_gradient_bilevelObj_sub_minimaxReducedObj_le h hα (alg.lam k ω)) le_rfl)
      have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg
        (div_nonneg (hypergradGapConst_nonneg h) hαpos.le) (norm_nonneg _))).2 htri
      nlinarith [sq_nonneg (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / alg.α -
        ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖)]
    have hb_int : Integrable (fun ω ↦ ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2) μ :=
      ((integrable_const _).add (hgΓ_lp.norm.integrable_sq.const_mul 2)).mono'
        (((continuous_pow 2).comp continuous_norm |>.comp
          (continuous_gradient_bilevelObj h)).comp_aestronglyMeasurable
          ((alg.lam_adapted k).aestronglyMeasurable.mono (ℱ.le k)))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_le ω)
    have hint := integral_mono_ae hb_int ((integrable_const _).fun_add
      (hgΓ_lp.norm.integrable_sq.const_mul 2)) (Filter.Eventually.of_forall hdiff_le)
    rwa [integral_add (integrable_const _) (hgΓ_lp.norm.integrable_sq.const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hint
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦ hpw k
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hs
  have havg : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / alg.α) ^ 2 +
        2 * ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          ∫ ω, ‖gradient (minimaxReducedObj L₁ L₂ alg.α) (alg.lam k ω)‖ ^ 2 ∂μ) :=
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (K : ℝ))).trans_eq
      (by field_simp [hKpos.ne'])
  refine havg.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left htel zero_le_two)).trans_eq ?_)
  field_simp [hηLam.ne']; ring

end LyapunovAndParametric

section ConcreteSchedules

/-- Base penalty multiplier `α₀ = 2 * ℓ₁₁ / μ₂ + 1` ensuring `2 * ℓ₁₁ / μ₂ < α₀ * K^c` for all
`K ≥ 1` and `c ≥ 0`. -/
def scaleBiOBaseAlpha (ℓ₁₁ μ₂ : ℝ) : ℝ := 2 * ℓ₁₁ / μ₂ + 1

/-- Defining formula for `scaleBiOBaseAlpha`. -/
theorem scaleBiOBaseAlpha_def (ℓ₁₁ μ₂ : ℝ) :
    scaleBiOBaseAlpha ℓ₁₁ μ₂ = 2 * ℓ₁₁ / μ₂ + 1 := by rfl

/-- Base inner step size `η₀ = 1 / (primalGapSmoothConst ... (scaleBiOBaseAlpha ℓ₁₁ μ₂) + 1)`. -/
def scaleBiOBaseInnerStep (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) : ℝ :=
  1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂) + 1)

/-- Defining formula for `scaleBiOBaseInnerStep`. -/
theorem scaleBiOBaseInnerStep_def (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) :
    scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ =
      1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂) + 1) := by rfl

/-- Base outer step size
`η_λ,0 = scaleBiOBaseInnerStep ... / (32 * J * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4)`. -/
def scaleBiOBaseOuterStep (J : ℕ) (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) : ℝ :=
  scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4)

/-- Defining formula for `scaleBiOBaseOuterStep`. -/
theorem scaleBiOBaseOuterStep_def (J : ℕ) (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ) :
    scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ =
      scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ /
        (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4) := by rfl

private lemma rpow_split_pow_le {K : ℝ} (hK1 : 1 ≤ K) {p q : ℝ} (hpq : p ≤ q) :
    K ^ p ≤ K ^ q := Real.rpow_le_rpow_of_exponent_le hK1 hpq

/-- Upper bound on `primalGap` in terms of `auxGap` without `α`-dependence on the constant term:
`primalGap L₁ L₂ α l w ≤ ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α + (1 + α) * auxGap L₂ l w`
for `2 * ℓ₁₁ / μ₂ < α`. -/
theorem primalGap_le_auxGap_add {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α : ℝ} (hα : 2 * ℓ₁₁ / μ₂ < α) (l : H₁) (w : H₂) :
    primalGap L₁ L₂ α l w ≤
      ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α + (1 + α) * auxGap L₂ l w := by
  have hα' : ℓ₁₁ / μ₂ < α :=
    (div_le_div_of_nonneg_right (by linarith [h.hℓ₁₁]) h.hμ₂.le).trans_lt hα
  have hgap_eq : primalGap L₁ L₂ α l w =
      (L₁ l w - L₁ l (lowerOpt L₂ l)) +
        (bilevelObj L₁ L₂ l - minimaxReducedObj L₁ L₂ α l) + α * auxGap L₂ l w := by
    simp only [primalGap_def, upperEnvelope_def, bilevelObj_def, auxGap_def]; ring
  have hL₁_diff : L₁ l w - L₁ l (lowerOpt L₂ l) ≤ ℓ₁₀ * ‖w - lowerOpt L₂ l‖ :=
    (le_abs_self _).trans (h.L₁_lipschitz_w l w (lowerOpt L₂ l))
  have h_amgm : ℓ₁₀ * ‖w - lowerOpt L₂ l‖ ≤
      ℓ₁₀ ^ 2 / (2 * μ₂) + (μ₂ / 2) * ‖w - lowerOpt L₂ l‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (ℓ₁₀ - μ₂ * ‖w - lowerOpt L₂ l‖)] :
        2 * μ₂ * (ℓ₁₀ * ‖w - lowerOpt L₂ l‖) ≤ ℓ₁₀ ^ 2 + μ₂ ^ 2 * ‖w - lowerOpt L₂ l‖ ^ 2)
      (inv_pos.2 (mul_pos zero_lt_two h.hμ₂)).le
    have hl : (2 * μ₂)⁻¹ * (2 * μ₂ * (ℓ₁₀ * ‖w - lowerOpt L₂ l‖)) =
        ℓ₁₀ * ‖w - lowerOpt L₂ l‖ := by field_simp [h.hμ₂.ne']
    have hr : (2 * μ₂)⁻¹ * (ℓ₁₀ ^ 2 + μ₂ ^ 2 * ‖w - lowerOpt L₂ l‖ ^ 2) =
        ℓ₁₀ ^ 2 / (2 * μ₂) + (μ₂ / 2) * ‖w - lowerOpt L₂ l‖ ^ 2 := by field_simp [h.hμ₂.ne']
    linarith
  have h_grow : (μ₂ / 2) * ‖w - lowerOpt L₂ l‖ ^ 2 ≤ auxGap L₂ l w := by
    simpa only [auxGap_def] using
      (h.L₂_strongConvex l).half_mul_norm_sub_sq_le_of_isMin
        (isMinOn_lowerOpt_of_assumptions h l) w
  have h_val := bilevelObj_sub_minimaxReducedObj_le h hα' l
  linarith

/-- General power-law complexity schedule for `ScaleBiOIterate` with `α = α₀ * K ^ c`,
`ηu = ηw = η₀ / K ^ a`, and `ηLam = ηLam₀ / K ^ b` under `0 ≤ c ≤ a ≤ b` and `K ≥ 1`. -/
theorem bilevel_complexity_power_schedule
    {H₁ H₂ Ω : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ}
    {J B : ℕ} {Bu Bw : Fin J → Type*}
    [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
    [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {a b c α₀ η₀ ηLam₀ : ℝ} (hc0 : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b)
    (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K)
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ c) (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ a)
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ a) (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ b) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 * (K : ℝ) ^ (-(2 * c)) +
        (4 / ηLam₀) * ((∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ +
            (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) +
          (4 * (J : ℝ) * (ηLam₀ / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1)) *
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ) * (K : ℝ) ^ (a + c - b) +
          (16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) *
            (∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a - b)) *
            (K : ℝ) ^ (b - 1) +
        (4 * primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ * ηLam₀ * (K : ℝ) ^ (c - b) +
          32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
            primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ * η₀ * (K : ℝ) ^ (c - a)) *
          (alg.σ₁ ^ 2 / (B : ℝ)) +
        (16 * primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ * α₀ ^ 2 * ηLam₀ *
            (K : ℝ) ^ (3 * c - b) +
          (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * auxGapSmoothConst ℓ₂₁ μ₂ * η₀ +
            32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
              primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ * η₀) *
            (K : ℝ) ^ (3 * c - a)) * (alg.σ₂ ^ 2 / (B : ℝ)) := by
  have hbdd : BilevelBoundedBelow L₁ L₂ := (bilevelBoundedBelow_iff L₁ L₂).2 ⟨L_min, hL_min⟩
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.2 alg.hJ
  have hBpos : (0 : ℝ) < B := Nat.cast_pos.2 alg.hB
  have hKc1 : (1 : ℝ) ≤ (K : ℝ) ^ c := Real.one_le_rpow hK1 hc0
  have hKa_pos : 0 < (K : ℝ) ^ a := Real.rpow_pos_of_pos hKpos a
  have hKb_pos : 0 < (K : ℝ) ^ b := Real.rpow_pos_of_pos hKpos b
  have hKc_pos : 0 < (K : ℝ) ^ c := Real.rpow_pos_of_pos hKpos c
  have hKca : (K : ℝ) ^ c ≤ (K : ℝ) ^ a := rpow_split_pow_le hK1 hca
  have hKab : (K : ℝ) ^ a ≤ (K : ℝ) ^ b := rpow_split_pow_le hK1 hab
  have hαpos : 0 < alg.α := by rw [hα_eq]; exact mul_pos hα₀_pos hKc_pos
  have hηu_pos : 0 < alg.ηu := by rw [hηu_eq]; exact div_pos hη₀_pos hKa_pos
  have hηw_pos : 0 < alg.ηw := by rw [hηw_eq]; exact div_pos hη₀_pos hKa_pos
  have hηLam_pos : 0 < alg.ηLam := by rw [hηLam_eq]; exact div_pos hηLam₀_pos hKb_pos
  set LF₀ := primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀
  set LG := auxGapSmoothConst ℓ₂₁ μ₂
  set LF := primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ alg.α
  set LΓ := smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂
  have hLF₀_nn : 0 ≤ LF₀ := primalGapSmoothConst_nonneg h hα₀_pos.le
  have hLG_nn : 0 ≤ LG := auxGapSmoothConst_nonneg h.hℓ₂₁ h.hμ₂.le
  have hLΓ_nn : 0 ≤ LΓ := smoothnessConstantGamma_nonneg h
  have hLF_le : LF ≤ (K : ℝ) ^ c * LF₀ := by
    have hadd : (K : ℝ) ^ c * (ℓ₁₁ + α₀ * LG + LΓ) =
        (K : ℝ) ^ c * ℓ₁₁ + (α₀ * (K : ℝ) ^ c) * LG + (K : ℝ) ^ c * LΓ := by ring
    change ℓ₁₁ + alg.α * LG + LΓ ≤ (K : ℝ) ^ c * (ℓ₁₁ + α₀ * LG + LΓ)
    rw [hadd, hα_eq]
    linarith [le_mul_of_one_le_left h.hℓ₁₁ hKc1, le_mul_of_one_le_left hLΓ_nn hKc1]
  have hLG_le_LF₀ : LG * α₀ ≤ LF₀ := by
    change LG * α₀ ≤ ℓ₁₁ + α₀ * LG + LΓ; linarith [h.hℓ₁₁, hLΓ_nn]
  have hLΓ_le_LF₀ : LΓ ≤ LF₀ := by
    change LΓ ≤ ℓ₁₁ + α₀ * LG + LΓ; linarith [h.hℓ₁₁, mul_nonneg hα₀_pos.le hLG_nn]
  have hLF₀_le : α₀ * LG ≤ LF₀ := by linarith
  have hη₀_LF₀ : η₀ * (LF₀ + 1) ≤ 1 := by
    rw [one_div] at hη₀_le
    exact (mul_le_mul_of_nonneg_right hη₀_le (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))
  have hstep_u : alg.α * alg.ηu * LG ≤ 1 := by
    rw [hα_eq, hηu_eq]
    have hηαLG : η₀ * (α₀ * LG) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hLF₀_le.trans (le_add_of_nonneg_right zero_le_one))
        hη₀_pos.le).trans hη₀_LF₀
    calc (α₀ * (K : ℝ) ^ c) * (η₀ / (K : ℝ) ^ a) * LG
        = (η₀ * (α₀ * LG)) * ((K : ℝ) ^ c / (K : ℝ) ^ a) := by ring
      _ ≤ 1 * 1 := mul_le_mul hηαLG ((div_le_one hKa_pos).2 hKca) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hstep_w : alg.ηw * LF ≤ 1 := by
    rw [hηw_eq]
    have hηLF₀ : η₀ * LF₀ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη₀_pos.le).trans hη₀_LF₀
    calc (η₀ / (K : ℝ) ^ a) * LF ≤ (η₀ / (K : ℝ) ^ a) * ((K : ℝ) ^ c * LF₀) :=
          mul_le_mul_of_nonneg_left hLF_le (div_pos hη₀_pos hKa_pos).le
      _ = (η₀ * LF₀) * ((K : ℝ) ^ c / (K : ℝ) ^ a) := by ring
      _ ≤ 1 * 1 := mul_le_mul hηLF₀ ((div_le_one hKa_pos).2 hKca) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hcoeff_ratio : (ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α) ≤ 1 / 2 + ℓ₂₁ / μ₂ := by
    have hsplit : (ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α) = ℓ₁₁ / (μ₂ * alg.α) + ℓ₂₁ / μ₂ := by
      field_simp [h.hμ₂.ne', hαpos.ne']
    have hhalf : ℓ₁₁ / (μ₂ * alg.α) ≤ 1 / 2 := by
      rw [div_le_iff₀ (mul_pos h.hμ₂ hαpos)]
      have h2 := (div_lt_iff₀ h.hμ₂).1 hα_gt; linarith
    linarith
  have hsq_ratio : ((ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α)) ^ 2 + 1 ≤ (1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1 := by
    have hnn : 0 ≤ (ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α) :=
      div_nonneg (add_nonneg h.hℓ₁₁ (mul_nonneg hαpos.le h.hℓ₂₁)) (mul_pos h.hμ₂ hαpos).le
    linarith [sq_le_sq₀ hnn (by linarith) |>.2 hcoeff_ratio]
  have hden_pos : 0 < 32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4 := by positivity
  have hηLam_ratio : ηLam₀ * (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4) ≤ η₀ :=
    (mul_le_mul_of_nonneg_right hηLam₀_le hden_pos.le).trans_eq (div_mul_cancel₀ η₀ hden_pos.ne')
  have hratio_u : 6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) * alg.ηLam ≤ alg.ηu := by
    have h1 : (ℓ₂₁ / μ₂) ^ 2 + 1 ≤ (1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1 := by
      nlinarith [div_nonneg h.hℓ₂₁ h.hμ₂.le]
    have h2a : 6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) ≤
        32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4 :=
      (mul_le_mul (by linarith [hJpos.le]) h1 (by positivity) (by positivity)).trans
        (le_add_of_nonneg_right (by norm_num))
    have h2 : 6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) * ηLam₀ ≤ η₀ :=
      (mul_le_mul_of_nonneg_right h2a hηLam₀_pos.le).trans
        (by linarith [mul_comm ηLam₀ (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4)])
    rw [hηLam_eq, hηu_eq]
    calc 6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) * (ηLam₀ / (K : ℝ) ^ b)
        = (6 * (J : ℝ) * ((ℓ₂₁ / μ₂) ^ 2 + 1) * ηLam₀) / (K : ℝ) ^ b := by ring
      _ ≤ η₀ / (K : ℝ) ^ b := div_le_div_of_nonneg_right h2 hKb_pos.le
      _ ≤ η₀ / (K : ℝ) ^ a := div_le_div_of_nonneg_left hη₀_pos.le hKa_pos hKab
  have hratio_w : 32 * (J : ℝ) * (((ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α)) ^ 2 + 1) * alg.ηLam ≤
      alg.ηw := by
    have h2a : 32 * (J : ℝ) * (((ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α)) ^ 2 + 1) ≤
        32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4 :=
      (mul_le_mul_of_nonneg_left hsq_ratio (by positivity)).trans
        (le_add_of_nonneg_right (by norm_num))
    have h2 : 32 * (J : ℝ) * (((ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α)) ^ 2 + 1) * ηLam₀ ≤ η₀ :=
      (mul_le_mul_of_nonneg_right h2a hηLam₀_pos.le).trans
        (by linarith [mul_comm ηLam₀ (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4)])
    rw [hηLam_eq, hηw_eq]
    calc _ = (32 * (J : ℝ) * (((ℓ₁₁ + alg.α * ℓ₂₁) / (μ₂ * alg.α)) ^ 2 + 1) * ηLam₀) /
          (K : ℝ) ^ b := by ring
      _ ≤ η₀ / (K : ℝ) ^ b := div_le_div_of_nonneg_right h2 hKb_pos.le
      _ ≤ η₀ / (K : ℝ) ^ a := div_le_div_of_nonneg_left hη₀_pos.le hKa_pos hKab
  set wG := lyapWeightG J ℓ₂₁ μ₂ alg.ηLam alg.ηu alg.α
  set wF := lyapWeightF J ℓ₁₁ ℓ₂₁ μ₂ alg.ηLam alg.ηw alg.α
  have hwG_le := lyapWeightG_le hηu_pos hαpos.le hratio_u
  have hwF_le := lyapWeightF_le hηw_pos hratio_w
  have hS_le : LΓ + wG * LG + wF * LF ≤ 2 * (K : ℝ) ^ c * LF₀ := by
    have h1 : wG * LG ≤ (2 / 3) * (alg.α * LG) :=
      (mul_le_mul_of_nonneg_right hwG_le hLG_nn).trans_eq (by ring)
    have h2 : (2 / 3) * (alg.α * LG) = (2 / 3) * ((K : ℝ) ^ c * (α₀ * LG)) := by
      rw [hα_eq]; ring
    have h3 : wF * LF ≤ (1 / 2) * ((K : ℝ) ^ c * LF₀) :=
      (mul_le_mul_of_nonneg_right hwF_le (primalGapSmoothConst_nonneg h hαpos.le)).trans
        (mul_le_mul_of_nonneg_left hLF_le (by norm_num))
    have h4 : LΓ ≤ (K : ℝ) ^ c * LΓ := le_mul_of_one_le_left hLΓ_nn hKc1
    have h5 : (2 / 3) * ((K : ℝ) ^ c * (α₀ * LG)) + (K : ℝ) ^ c * LΓ ≤
        (3 / 2) * (K : ℝ) ^ c * LF₀ := by
      have hLF₀_eq : LF₀ = ℓ₁₁ + α₀ * LG + LΓ := primalGapSmoothConst_def ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀
      have h6 : (2 / 3) * (α₀ * LG) + LΓ ≤ (3 / 2) * LF₀ := by
        rw [hLF₀_eq]; linarith [h.hℓ₁₁, mul_nonneg hα₀_pos.le hLG_nn, hLΓ_nn]
      calc (2 / 3) * ((K : ℝ) ^ c * (α₀ * LG)) + (K : ℝ) ^ c * LΓ
          = (K : ℝ) ^ c * ((2 / 3) * (α₀ * LG) + LΓ) := by ring
        _ ≤ (K : ℝ) ^ c * ((3 / 2) * LF₀) := mul_le_mul_of_nonneg_left h6 hKc_pos.le
        _ = (3 / 2) * (K : ℝ) ^ c * LF₀ := by ring
    linarith
  have hstep_lam : (LΓ + wG * LG + wF * LF) * alg.ηLam ≤ 1 / 2 := by
    have h4a : 4 * ηLam₀ ≤ η₀ := by
      have hm : 0 ≤ ηLam₀ * (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) := by positivity
      linarith [hηLam_ratio]
    have h4 : 2 * ηLam₀ * LF₀ ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right h4a hLF₀_nn
      have hmul2 := mul_le_mul_of_nonneg_left
        (le_add_of_le_of_nonneg le_rfl zero_le_one : LF₀ ≤ LF₀ + 1) hη₀_pos.le
      linarith [hη₀_LF₀]
    rw [hηLam_eq]
    calc (LΓ + wG * LG + wF * LF) * (ηLam₀ / (K : ℝ) ^ b)
        ≤ (2 * (K : ℝ) ^ c * LF₀) * (ηLam₀ / (K : ℝ) ^ b) :=
          mul_le_mul_of_nonneg_right hS_le (div_pos hηLam₀_pos hKb_pos).le
      _ = (2 * ηLam₀ * LF₀) * ((K : ℝ) ^ c / (K : ℝ) ^ b) := by ring
      _ ≤ (1 / 2) * 1 := mul_le_mul h4 ((div_le_one hKb_pos).2 (hKca.trans hKab))
          (by positivity) (by norm_num)
      _ = 1 / 2 := mul_one _
  have hparam := bilevel_complexity_parametric alg h hbdd hηu_pos hηw_pos hηLam_pos hα_gt
    hstep_u hstep_w hratio_u hratio_w hstep_lam hK
  have hwG_bnd : wG = 4 * (J : ℝ) * (ηLam₀ / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1) *
      (K : ℝ) ^ (a + c - b) := by
    rw [show wG = lyapWeightG .. from rfl, lyapWeightG_def, hηLam_eq, hηu_eq, hα_eq]
    have hpow : (K : ℝ) ^ a * (K : ℝ) ^ c / (K : ℝ) ^ b = (K : ℝ) ^ (a + c - b) := by
      rw [← Real.rpow_add hKpos, ← Real.rpow_sub hKpos]
    rw [← hpow]; field_simp [hη₀_pos.ne', hKb_pos.ne', hKa_pos.ne']
  have hwF_bnd : wF ≤ 16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
      (K : ℝ) ^ (a - b) := by
    rw [show wF = lyapWeightF .. from rfl, lyapWeightF_def, hηLam_eq, hηw_eq]
    have hpow : (K : ℝ) ^ a / (K : ℝ) ^ b = (K : ℝ) ^ (a - b) := (Real.rpow_sub hKpos a b).symm
    have h1 := mul_le_mul_of_nonneg_left hsq_ratio (by positivity : 0 ≤ 16 * (J : ℝ) *
      ((ηLam₀ / (K : ℝ) ^ b) / (η₀ / (K : ℝ) ^ a)))
    refine h1.trans_eq ?_; rw [← hpow]; field_simp [hη₀_pos.ne', hKb_pos.ne', hKa_pos.ne']
  have hinit_le : ∫ ω, alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ 0 ω ∂μ ≤
      (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) +
        (4 * (J : ℝ) * (ηLam₀ / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1)) *
          (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ) * (K : ℝ) ^ (a + c - b) +
        (16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) *
          (∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a - b) := by
    rw [alg.integral_lyapunovPotential_eq h hα_gt 0]
    have hgam_le : ∫ ω, minimaxReducedObj L₁ L₂ alg.α (alg.lam 0 ω) ∂μ -
        ⨅ l : H₁, minimaxReducedObj L₁ L₂ alg.α l ≤
        ∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀ := by
      have hbi_cont : Continuous (bilevelObj L₁ L₂) := continuous_iff_continuousAt.2 fun l ↦
        (hasGradientAt_bilevelObj h l).differentiableAt.continuousAt
      have hgam_cont : Continuous (minimaxReducedObj L₁ L₂ alg.α) :=
        (hasLipschitzGrad_minimaxReducedObj h hα_gt).continuous
      have hdiff_i : Integrable (fun ω ↦ bilevelObj L₁ L₂ (alg.lam 0 ω) -
          minimaxReducedObj L₁ L₂ alg.α (alg.lam 0 ω)) μ := by
        refine Integrable.of_bound ((hbi_cont.sub hgam_cont).comp_aestronglyMeasurable
          ((alg.lam_adapted 0).aestronglyMeasurable.mono (ℱ.le 0)))
          ((ℓ₁₀ ^ 2 / (2 * μ₂)) / alg.α) (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        exact abs_bilevelObj_sub_minimaxReducedObj_le h hα_gt (alg.lam 0 ω)
      have hbi0 : Integrable (fun ω ↦ bilevelObj L₁ L₂ (alg.lam 0 ω)) μ := by
        simpa only [sub_add_cancel] using
          hdiff_i.fun_add (alg.minimaxReducedObj_integrable h hα_gt 0)
      have hbi_int : Integrable (fun ω ↦ bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) μ :=
        hbi0.sub (integrable_const L_min)
      have hgam_int : Integrable (fun ω ↦ minimaxReducedObj L₁ L₂ alg.α (alg.lam 0 ω) -
          ⨅ l : H₁, minimaxReducedObj L₁ L₂ alg.α l) μ :=
        (alg.minimaxReducedObj_integrable h hα_gt 0).sub (integrable_const _)
      have hbi_const : Integrable (fun ω ↦ (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) +
          (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) μ := hbi_int.add (integrable_const _)
      have h_int_mono := integral_mono hgam_int hbi_const fun ω ↦ by
        have hdiv : (ℓ₁₀ ^ 2 / (2 * μ₂)) / alg.α ≤ (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀ := by
          rw [hα_eq]
          exact div_le_div_of_nonneg_left (by positivity [h.hℓ₁₀, h.hμ₂.le]) hα₀_pos
            (le_mul_of_one_le_right hα₀_pos.le hKc1)
        exact (minimaxReducedObj_sub_ciInf_le h hL_min hα_gt (alg.lam 0 ω)).trans
          (add_le_add le_rfl hdiv)
      rw [integral_sub (alg.minimaxReducedObj_integrable h hα_gt 0) (integrable_const _),
        integral_add hbi_int (integrable_const _), integral_const, integral_const,
        probReal_univ, smul_eq_mul, one_mul, smul_eq_mul, one_mul] at h_int_mono
      exact h_int_mono
    have hu_nn : 0 ≤ ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ :=
      integral_nonneg (μ := μ) fun ω ↦ auxGap_nonneg h (alg.lam 0 ω) (alg.u 0 ω)
    have hw_nn : 0 ≤ ∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ :=
      integral_nonneg (μ := μ) fun ω ↦ primalGap_nonneg h hα_gt (alg.lam 0 ω) (alg.w 0 ω)
    have htG : wG * ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ =
        4 * (J : ℝ) * (ηLam₀ / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1) *
          (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ) * (K : ℝ) ^ (a + c - b) := by
      rw [hwG_bnd]; ring
    have htF : wF * ∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ ≤
        16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
          (∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a - b) := by
      exact (mul_le_mul_of_nonneg_right hwF_bnd hw_nn).trans_eq (by ring)
    linarith
  have ht1 : 2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / alg.α) ^ 2 =
      2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 * (K : ℝ) ^ (-(2 * c)) := by
    rw [hα_eq, Real.rpow_neg hKpos.le, mul_comm 2 c, Real.rpow_mul hKpos.le, Real.rpow_two]; ring
  have ht2_pref : 4 / (alg.ηLam * (K : ℝ)) = (4 / ηLam₀) * (K : ℝ) ^ (b - 1) := by
    rw [hηLam_eq, Real.rpow_sub hKpos, Real.rpow_one]; field_simp [hηLam₀_pos.ne', hKpos.ne']
  have ht2 : (4 / (alg.ηLam * (K : ℝ))) * ∫ ω, alg.lyapunovPotential ℓ₁₁ ℓ₂₁ μ₂ 0 ω ∂μ ≤
      (4 / ηLam₀) * ((∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ +
          (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) +
        (4 * (J : ℝ) * (ηLam₀ / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1)) *
          (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ) * (K : ℝ) ^ (a + c - b) +
        (16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) *
          (∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a - b)) *
          (K : ℝ) ^ (b - 1) := by
    rw [ht2_pref]
    exact (mul_le_mul_of_nonneg_left hinit_le (by positivity)).trans_eq (by ring)
  have ht3 : 2 * (LΓ + wG * LG + wF * LF) * alg.ηLam *
        ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) ≤
      (4 * LF₀ * ηLam₀ * (K : ℝ) ^ (c - b)) * (alg.σ₁ ^ 2 / (B : ℝ)) +
        (16 * LF₀ * α₀ ^ 2 * ηLam₀ * (K : ℝ) ^ (3 * c - b)) * (alg.σ₂ ^ 2 / (B : ℝ)) := by
    have hvar_nn : 0 ≤ (alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ) := by positivity
    have h3a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS_le zero_le_two) (mul_nonneg hηLam_pos.le hvar_nn)
    have hcb : (K : ℝ) ^ c / (K : ℝ) ^ b = (K : ℝ) ^ (c - b) := (Real.rpow_sub hKpos c b).symm
    have hc3b : (K : ℝ) ^ c * ((K : ℝ) ^ c) ^ 2 / (K : ℝ) ^ b = (K : ℝ) ^ (3 * c - b) := by
      rw [← Real.rpow_two ((K : ℝ) ^ c), ← Real.rpow_mul hKpos.le, ← Real.rpow_add hKpos,
        ← Real.rpow_sub hKpos]
      congr 1; ring
    calc 2 * (LΓ + wG * LG + wF * LF) * alg.ηLam *
          ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ))
        = 2 * (LΓ + wG * LG + wF * LF) * (alg.ηLam *
            ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ))) := by ring
      _ ≤ 2 * (2 * (K : ℝ) ^ c * LF₀) * (alg.ηLam *
            ((alg.σ₁ ^ 2 + 4 * alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ))) := h3a
      _ = 4 * LF₀ * ηLam₀ * ((K : ℝ) ^ c / (K : ℝ) ^ b) * (alg.σ₁ ^ 2 / (B : ℝ)) +
            16 * LF₀ * α₀ ^ 2 * ηLam₀ *
              ((K : ℝ) ^ c * ((K : ℝ) ^ c) ^ 2 / (K : ℝ) ^ b) * (alg.σ₂ ^ 2 / (B : ℝ)) := by
          rw [hηLam_eq, hα_eq]; ring
      _ = _ := by rw [hcb, hc3b]
  have ht4 : (4 / alg.ηLam) * (wG * (LG / 2 * (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) *
        (alg.σ₂ ^ 2 / (B : ℝ)))) =
      (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * LG * η₀ * (K : ℝ) ^ (3 * c - a)) *
        (alg.σ₂ ^ 2 / (B : ℝ)) := by
    have hca3 : ((K : ℝ) ^ c) ^ 3 / (K : ℝ) ^ a = (K : ℝ) ^ (3 * c - a) := by
      rw [← Real.rpow_natCast ((K : ℝ) ^ c) 3, ← Real.rpow_mul hKpos.le, ← Real.rpow_sub hKpos]
      congr 1; ring
    rw [show wG = lyapWeightG .. from rfl, lyapWeightG_def]
    calc (4 / alg.ηLam) * (4 * (J : ℝ) * (alg.ηLam / alg.ηu) * alg.α * ((ℓ₂₁ / μ₂) ^ 2 + 1) *
          (LG / 2 * (alg.α ^ 2 * alg.ηu ^ 2 / (J : ℝ)) * (alg.σ₂ ^ 2 / (B : ℝ))))
        = 8 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * LG * (alg.α ^ 3 * alg.ηu) * (alg.σ₂ ^ 2 / (B : ℝ)) := by
          field_simp [hηLam_pos.ne', hηu_pos.ne', hJpos.ne']; ring
      _ = 8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * LG * η₀ *
            (((K : ℝ) ^ c) ^ 3 / (K : ℝ) ^ a) * (alg.σ₂ ^ 2 / (B : ℝ)) := by
          rw [hα_eq, hηu_eq]; ring
      _ = _ := by rw [hca3]
  have ht5 : (4 / alg.ηLam) * (wF * (LF / 2 * (alg.ηw ^ 2 / (J : ℝ)) *
        ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)))) ≤
      (32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀ * η₀ * (K : ℝ) ^ (c - a)) *
          (alg.σ₁ ^ 2 / (B : ℝ)) +
        (32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀ * η₀ * (K : ℝ) ^ (3 * c - a)) *
          (alg.σ₂ ^ 2 / (B : ℝ)) := by
    have hwF_exact : wF ≤ 16 * (J : ℝ) * (alg.ηLam / alg.ηw) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) := by
      rw [show wF = lyapWeightF .. from rfl, lyapWeightF_def]
      exact mul_le_mul_of_nonneg_left hsq_ratio (by positivity)
    have hLF_nn : 0 ≤ LF := primalGapSmoothConst_nonneg h hαpos.le
    have hfac_nn : 0 ≤ LF / 2 * (alg.ηw ^ 2 / (J : ℝ)) *
        ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) := by positivity
    have h1 : (4 / alg.ηLam) * (wF * (LF / 2 * (alg.ηw ^ 2 / (J : ℝ)) *
          ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)))) ≤
        32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (LF * alg.ηw) *
          ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwF_exact hfac_nn)
        (by positivity : 0 ≤ 4 / alg.ηLam)).trans_eq ?_
      field_simp [hηLam_pos.ne', hηw_pos.ne', hJpos.ne']; ring
    have h2 : LF * alg.ηw ≤ LF₀ * η₀ * (K : ℝ) ^ (c - a) := by
      rw [hηw_eq]
      refine (mul_le_mul_of_nonneg_right hLF_le (div_pos hη₀_pos hKa_pos).le).trans_eq ?_
      rw [show (K : ℝ) ^ c * LF₀ * (η₀ / (K : ℝ) ^ a) =
        LF₀ * η₀ * ((K : ℝ) ^ c / (K : ℝ) ^ a) by ring, ← Real.rpow_sub hKpos c a]
    have h3 : LF * alg.ηw * alg.α ^ 2 ≤ α₀ ^ 2 * LF₀ * η₀ * (K : ℝ) ^ (3 * c - a) := by
      have hm := mul_le_mul_of_nonneg_right h2 (sq_nonneg alg.α)
      refine hm.trans_eq ?_
      rw [hα_eq]
      have hpow : (K : ℝ) ^ (c - a) * ((K : ℝ) ^ c) ^ 2 = (K : ℝ) ^ (3 * c - a) := by
        rw [← Real.rpow_two ((K : ℝ) ^ c), ← Real.rpow_mul hKpos.le, ← Real.rpow_add hKpos]
        congr 1; ring
      calc LF₀ * η₀ * (K : ℝ) ^ (c - a) * (α₀ * (K : ℝ) ^ c) ^ 2
          = α₀ ^ 2 * LF₀ * η₀ * ((K : ℝ) ^ (c - a) * ((K : ℝ) ^ c) ^ 2) := by ring
        _ = _ := by rw [hpow]
    have h5a := mul_le_mul_of_nonneg_left h2 (by positivity :
      0 ≤ 32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (alg.σ₁ ^ 2 / (B : ℝ)))
    have h5b := mul_le_mul_of_nonneg_left h3 (by positivity :
      0 ≤ 32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (alg.σ₂ ^ 2 / (B : ℝ)))
    calc (4 / alg.ηLam) * (wF * (LF / 2 * (alg.ηw ^ 2 / (J : ℝ)) *
          ((alg.σ₁ ^ 2 + alg.α ^ 2 * alg.σ₂ ^ 2) / (B : ℝ))))
        ≤ 32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (alg.σ₁ ^ 2 / (B : ℝ)) * (LF * alg.ηw) +
            32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (alg.σ₂ ^ 2 / (B : ℝ)) *
              (LF * alg.ηw * alg.α ^ 2) := h1.trans_eq (by ring)
      _ ≤ _ := (add_le_add h5a h5b).trans_eq (by ring)
  exact (hparam.trans (add_le_add (add_le_add (add_le_add
    (add_le_add ht1.le ht2) ht3) ht4.le) ht5)).trans_eq (by ring)

end ConcreteSchedules

end Papers.arxiv_2406_19976


