module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Yiu Yau, Haoming Liu, Hoi-To Wai, "A
   Stochastic Approximation Approach for Efficient Decentralized Optimization on Random
   Networks", arXiv:2410.18774, https://arxiv.org/abs/2410.18774. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18774.Algorithms
public import Papers.arxiv_2410_18774.Assumptions

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Primal Update-Error and Network-Averaged Descent Bounds for `FSPDA-SA`

This module establishes Bochner integrability properties of per-step stochastic gradient sums and
proves the consensus-gradient update-error bound and network-averaged smooth objective descent
lemma for `FSPDA-SA` (`arXiv:2410.18774`) on `EuclideanSpace ℝ (Fin n × Fin d)` under standard
Lean axioms.

## Main declarations

- **Stochastic gradient second-moment and continuity helpers**:
  `integrable_norm_stackedStocGrad_sq`, `integrable_netAvg_stackedStocGrad`,
  `integrable_norm_sum_stocGrad_sq`, `integral_norm_sum_stocGrad_sq_eq`,
  `continuous_stackedGrad_oneTensor`.
- **Consensus-gradient update-error bounds**:
  `fspdaSa_update_err`, `fspdaSa_update_err_prod`.
- **Network-averaged smooth objective integrability and descent**:
  `integrable_fspdaSa_globalObj_next`, `fspdaSa_descent`, `fspdaSa_descent_prod`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.18774`), Appendix C:
- Auxiliary Lemma (`\label{lemma:update_err}`, lines 1760–1794): `fspdaSa_update_err`,
  `fspdaSa_update_err_prod`.
- Descent Lemma (`\label{lemma:descent}`, lines 1296–1301 and
  1391–1428): `integrable_fspdaSa_globalObj_next`, `fspdaSa_descent`, `fspdaSa_descent_prod`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix Kronecker RealInnerProductSpace BigOperators

namespace Papers.arxiv_2410_18774

/-! ### 1. Measurability and Bochner Integrability Helpers for Per-Agent Stochastic Gradients -/

private theorem norm_add_sq_le_two {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  linarith [norm_add_sq_real u v, norm_sub_sq_real u v, sq_nonneg ‖u - v‖]

/-- Bochner integrability of the squared stacked stochastic gradient norm
`‖stackedStocGrad stocGrad x ζ‖ ^ 2` under `Measure.pi P_i`. -/
theorem integrable_norm_stackedStocGrad_sq {n d : ℕ} {Ξ_i : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] (P_i : ∀ i, Measure (Ξ_i i))
    [∀ i, IsProbabilityMeasure (P_i i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ζ : ∀ i, Ξ_i i ↦ ‖stackedStocGrad stocGrad x ζ‖ ^ 2) (Measure.pi P_i) := by
  refine (((hvar.integrable_norm_stackedStocGrad_sub_sq x).const_mul 2).add
    (integrable_const (2 * ‖stackedGrad gradf x‖ ^ 2))).mono'
    (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
      (hvar.integrable_stackedStocGrad x).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  conv_lhs => rw [show stackedStocGrad stocGrad x ζ =
    (stackedStocGrad stocGrad x ζ - stackedGrad gradf x) + stackedGrad gradf x
    from (sub_add_cancel _ _).symm]
  exact norm_add_sq_le_two _ _

/-- Bochner integrability of the network-averaged stochastic gradient
`netAvg (stackedStocGrad stocGrad x ζ)` under `Measure.pi P_i`. -/
theorem integrable_netAvg_stackedStocGrad {n d : ℕ} {Ξ_i : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] (P_i : ∀ i, Measure (Ξ_i i))
    [∀ i, IsProbabilityMeasure (P_i i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ζ : ∀ i, Ξ_i i ↦ netAvg (stackedStocGrad stocGrad x ζ))
      (Measure.pi P_i) := by
  simp_rw [netAvg_stackedStocGrad]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_eval_pi P_i i (hvar.2.1 i (agentBlock x i))).smul ((n : ℝ)⁻¹)

/-- Bochner integrability of the squared sum of local stochastic gradients
`‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2` under `Measure.pi P_i`. -/
theorem integrable_norm_sum_stocGrad_sq {n d : ℕ} {Ξ_i : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] (P_i : ∀ i, Measure (Ξ_i i))
    [∀ i, IsProbabilityMeasure (P_i i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ζ : ∀ i, Ξ_i i ↦ ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2)
      (Measure.pi P_i) := by
  have hsum_int : Integrable
      (fun ζ : ∀ i, Ξ_i i ↦ ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))
      (Measure.pi P_i) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi P_i i (hvar.2.1 i (agentBlock x i))
  refine (((integrable_norm_stackedStocGrad_sq P_i hvar x).const_mul (n : ℝ)).mono'
    (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
      hsum_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_eq_sum_agentBlock]
  simp_rw [agentBlock_stackedStocGrad]
  have hcs : (∑ i : Fin n, ‖stocGrad i (agentBlock x i) (ζ i)‖) ^ 2 ≤
      (n : ℝ) * ∑ i : Fin n, ‖stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun i : Fin n ↦ ‖stocGrad i (agentBlock x i) (ζ i)‖)
  have htri : ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ≤
      ∑ i : Fin n, ‖stocGrad i (agentBlock x i) (ζ i)‖ := norm_sum_le _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

/-- Exact bias-variance decomposition of the expected squared norm of the summed local stochastic
gradients under `Measure.pi P_i`. -/
theorem integral_norm_sum_stocGrad_sq_eq {n d : ℕ} {Ξ_i : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] (P_i : ∀ i, Measure (Ξ_i i))
    [∀ i, IsProbabilityMeasure (P_i i)]
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} (hvar : HasBoundedGradVar P_i gradf stocGrad σ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    ∫ ζ : ∀ i, Ξ_i i, ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2
      ∂(Measure.pi P_i) =
    ∫ ζ : ∀ i, Ξ_i i,
      ‖∑ i : Fin n, (stocGrad i (agentBlock x i) (ζ i) - gradf i (agentBlock x i))‖ ^ 2
      ∂(Measure.pi P_i) + ‖∑ i : Fin n, gradf i (agentBlock x i)‖ ^ 2 := by
  let g_det := ∑ i : Fin n, gradf i (agentBlock x i)
  let δ : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin d) :=
    fun ζ ↦ ∑ i : Fin n, (stocGrad i (agentBlock x i) (ζ i) - gradf i (agentBlock x i))
  have hδ_int : Integrable δ (Measure.pi P_i) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi P_i i ((hvar.2.1 i (agentBlock x i)).sub (integrable_const _))
  have hδ_zero : ∫ ζ, δ ζ ∂(Measure.pi P_i) = 0 := by
    have hterm_int : ∀ i ∈ Finset.univ,
        Integrable (fun ζ : ∀ l, Ξ_i l ↦ stocGrad i (agentBlock x i) (ζ i) -
          gradf i (agentBlock x i)) (Measure.pi P_i) :=
      fun i _ ↦ integrable_eval_pi P_i i
        (g := fun ξ ↦ stocGrad i (agentBlock x i) ξ - gradf i (agentBlock x i))
        ((hvar.2.1 i (agentBlock x i)).sub (integrable_const _))
    dsimp only [δ]
    rw [integral_finsetSum Finset.univ hterm_int]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_eval_pi P_i i
      (g := fun ξ ↦ stocGrad i (agentBlock x i) ξ - gradf i (agentBlock x i))
      ((hvar.2.1 i (agentBlock x i)).sub (integrable_const _)),
      integral_sub (hvar.2.1 i _) (integrable_const _), hvar.2.2.1 i _, integral_const,
      probReal_univ, one_smul, sub_self]
  have hδ_sq_int : Integrable (fun ζ ↦ ‖δ ζ‖ ^ 2) (Measure.pi P_i) := by
    refine (((integrable_norm_sum_stocGrad_sq P_i hvar x).const_mul 2).add
      (integrable_const (2 * ‖g_det‖ ^ 2))).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        hδ_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsplit : δ ζ = (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)) + (-g_det) := by
      dsimp only [δ, g_det]; rw [Finset.sum_sub_distrib, sub_eq_add_neg]
    rw [hsplit]
    simpa only [norm_neg] using norm_add_sq_le_two
      (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)) (-g_det)
  have hexp : ∀ ζ, ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 =
      (‖δ ζ‖ ^ 2 + ‖g_det‖ ^ 2) + 2 * inner ℝ g_det (δ ζ) := fun ζ ↦ by
    have hsplit : (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)) = δ ζ + g_det := by
      dsimp only [δ, g_det]; rw [Finset.sum_sub_distrib, sub_add_cancel]
    rw [hsplit, norm_add_sq_real, real_inner_comm]; ring
  simp_rw [hexp]
  have hinner_int : Integrable (fun ζ ↦ 2 * inner ℝ g_det (δ ζ)) (Measure.pi P_i) :=
    ((innerSL ℝ g_det).integrable_comp hδ_int).const_mul 2
  have hpart1 : Integrable (fun ζ ↦ ‖δ ζ‖ ^ 2 + ‖g_det‖ ^ 2) (Measure.pi P_i) :=
    hδ_sq_int.add (integrable_const _)
  rw [integral_add hpart1 hinner_int,
    integral_add hδ_sq_int (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul]
  have hinner_zero : ∫ ζ, inner ℝ g_det (δ ζ) ∂(Measure.pi P_i) = 0 := by
    simpa only [innerSL_apply_apply, hδ_zero, map_zero] using
      (innerSL ℝ g_det).integral_comp_comm hδ_int
  rw [hinner_zero, mul_zero, add_zero]

/-- Continuity of `z ↦ stackedGrad gradf (oneTensor n z)` under `IsSmoothLowerBounded`. -/
theorem continuous_stackedGrad_oneTensor {n d : ℕ} {L f_star : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ stackedGrad gradf (oneTensor n z)) := by
  classical
  have hsum : (fun z : EuclideanSpace ℝ (Fin d) ↦ stackedGrad gradf (oneTensor n z)) =
      fun z ↦ ∑ p : Fin n × Fin d, (gradf p.1 z p.2) • EuclideanSpace.single p 1 := by
    ext z ⟨i, k⟩
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single (i, k)]
    · simp [stackedGrad_def]
    · intro p _ hp
      rw [WithLp.ofLp_smul, Pi.smul_apply, PiLp.ofLp_single, Pi.single_eq_of_ne' hp, smul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum]
  refine Finset.univ.induction_on (by simpa using continuous_const) ?_
  intro p s hp ih
  simp_rw [Finset.sum_insert hp]
  have hc : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ gradf p.1 z p.2) :=
    (EuclideanSpace.proj p.2).continuous.comp (hsmooth.1 p.1).continuous_grad
  exact (hc.smul continuous_const).add ih

/-! ### 2. Auxiliary Update-Error Lemma and Network-Averaged Descent Lemma -/

/-- Conditional expectation bound on the squared consensus-gradient increment
$\|\nabla \mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}}^{t+1}) -
\nabla \mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}}^t)\|^2$ over per-agent data draws
`Measure.pi P_i`. -/
theorem fspdaSa_update_err {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (α η γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (ξ_a : E × Fin d → ℝ) :
    ∫ ζ : ∀ i, Ξ_i i,
      ‖stackedGrad gradf
          (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
            (stackedStocGrad stocGrad x ζ) ξ_a))) -
        stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 ∂(Measure.pi P_i) ≤
    4 * α ^ 2 * (n : ℝ) * L ^ 2 *
      (avgVar σ / (2 * (n : ℝ)) + ‖globalGrad gradf (netAvg x)‖ ^ 2 +
        (L ^ 2 / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL_nn : 0 ≤ L := hsmooth.nonneg_L hn
  let x_next : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ζ) ξ_a
  have havg_diff : ∀ ζ, netAvg (x_next ζ) - netAvg x =
      -((α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)) := fun ζ ↦ by
    dsimp only [x_next]
    rw [netAvg_fspdaSaPrimalStep α η γ hA0]
    simp only [agentBlock_stackedStocGrad, sub_sub_cancel_left]
  have hpw : ∀ ζ,
      ‖stackedGrad gradf (oneTensor n (netAvg (x_next ζ))) -
        stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 ≤
      (α ^ 2 * L ^ 2 / (n : ℝ)) *
        ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 := fun ζ ↦ by
    have hlip_sum :
        ‖stackedGrad gradf (oneTensor n (netAvg (x_next ζ))) -
          stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 ≤
        (n : ℝ) * L ^ 2 * ‖netAvg (x_next ζ) - netAvg x‖ ^ 2 := by
      rw [norm_sq_eq_sum_agentBlock]
      calc ∑ i : Fin n,
            ‖agentBlock (stackedGrad gradf (oneTensor n (netAvg (x_next ζ))) -
              stackedGrad gradf (oneTensor n (netAvg x))) i‖ ^ 2
          ≤ ∑ _i : Fin n, L ^ 2 * ‖netAvg (x_next ζ) - netAvg x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [agentBlock_sub, agentBlock_stackedGrad, agentBlock_stackedGrad,
              agentBlock_oneTensor, agentBlock_oneTensor]
            exact (pow_le_pow_left₀ (norm_nonneg _)
              ((hsmooth.1 i).lipschitz (netAvg (x_next ζ)) (netAvg x)) 2).trans_eq
              (mul_pow L _ 2)
        _ = (n : ℝ) * L ^ 2 * ‖netAvg (x_next ζ) - netAvg x‖ ^ 2 := by simp [mul_assoc]
    have hnorm_diff : ‖netAvg (x_next ζ) - netAvg x‖ ^ 2 =
        (α / (n : ℝ)) ^ 2 * ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 := by
      rw [havg_diff ζ, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm_diff] at hlip_sum
    exact hlip_sum.trans_eq (by field_simp [hn_pos.ne'])
  have havg_int : Integrable (fun ζ ↦ netAvg (x_next ζ)) (Measure.pi P_i) := by
    have heq : (fun ζ ↦ netAvg (x_next ζ)) = fun ζ ↦
        netAvg x - α • netAvg (stackedStocGrad stocGrad x ζ) := by
      ext ζ; dsimp only [x_next]
      rw [netAvg_fspdaSaPrimalStep α η γ hA0, netAvg_stackedStocGrad, smul_smul, div_eq_mul_inv]
      simp only [agentBlock_stackedStocGrad]
    rw [heq]
    exact (integrable_const _).sub ((integrable_netAvg_stackedStocGrad P_i hvar x).smul α)
  have hgrad_cont := continuous_stackedGrad_oneTensor (n := n) hsmooth
  have hint_lhs : Integrable (fun ζ ↦
      ‖stackedGrad gradf (oneTensor n (netAvg (x_next ζ))) -
        stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2) (Measure.pi P_i) := by
    refine ((integrable_norm_sum_stocGrad_sq P_i hvar x).const_mul
      (α ^ 2 * L ^ 2 / (n : ℝ))).mono'
      ((((continuous_pow 2).comp continuous_norm).comp
        (hgrad_cont.sub continuous_const)).comp_aestronglyMeasurable
          havg_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpw ζ
  calc ∫ ζ, ‖stackedGrad gradf (oneTensor n (netAvg (x_next ζ))) -
          stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 ∂(Measure.pi P_i)
      ≤ ∫ ζ, (α ^ 2 * L ^ 2 / (n : ℝ)) *
          ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 ∂(Measure.pi P_i) :=
        integral_mono hint_lhs ((integrable_norm_sum_stocGrad_sq P_i hvar x).const_mul _) hpw
    _ = (α ^ 2 * L ^ 2 / (n : ℝ)) *
          ∫ ζ, ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 ∂(Measure.pi P_i) :=
        integral_const_mul _ _
    _ ≤ (α ^ 2 * L ^ 2 / (n : ℝ)) *
          ((n : ℝ) * avgVar σ +
            (2 * (n : ℝ) * L ^ 2 *
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
              2 * (n : ℝ) ^ 2 * ‖globalGrad gradf (netAvg x)‖ ^ 2)) := by
        rw [integral_norm_sum_stocGrad_sq_eq P_i hvar x]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ (hsmooth.norm_sum_gradf_sq_le hn x))
          (by positivity)
        rw [mul_avgVar_eq_sum hn]
        exact hvar.integral_norm_sum_stocGrad_sub_sq_le x
    _ ≤ 4 * α ^ 2 * (n : ℝ) * L ^ 2 *
          (avgVar σ / (2 * (n : ℝ)) + ‖globalGrad gradf (netAvg x)‖ ^ 2 +
            (L ^ 2 / (n : ℝ)) *
              (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) := by
        have hK_nn : 0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x :=
          matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x
        have hdiff : 4 * α ^ 2 * (n : ℝ) * L ^ 2 *
              (avgVar σ / (2 * (n : ℝ)) + ‖globalGrad gradf (netAvg x)‖ ^ 2 +
                (L ^ 2 / (n : ℝ)) *
                  (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) -
            (α ^ 2 * L ^ 2 / (n : ℝ)) *
              ((n : ℝ) * avgVar σ +
                (2 * (n : ℝ) * L ^ 2 *
                    (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
                  2 * (n : ℝ) ^ 2 * ‖globalGrad gradf (netAvg x)‖ ^ 2)) =
            α ^ 2 * L ^ 2 * (avgVar σ + 2 * (n : ℝ) * ‖globalGrad gradf (netAvg x)‖ ^ 2 +
              2 * L ^ 2 *
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) := by
          field_simp [hn_pos.ne']; ring
        have hnn : 0 ≤ α ^ 2 * L ^ 2 *
            (avgVar σ + 2 * (n : ℝ) * ‖globalGrad gradf (netAvg x)‖ ^ 2 +
              2 * L ^ 2 *
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) :=
          mul_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg L))
            (add_nonneg (add_nonneg (avgVar_nonneg σ) (by positivity)) (by positivity))
        linarith

/-- Product-measure conditional expectation bound on
$\|\nabla \mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}}^{t+1}) -
\nabla \mathbf{f}(\mathbf{1}_\otimes \bar{\mathbf{x}}^t)\|^2$ over `(Measure.pi P_i).prod P_a`. -/
theorem fspdaSa_update_err_prod {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (α η γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      ‖stackedGrad gradf
          (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
            (stackedStocGrad stocGrad x ω.1) (mask ω.2)))) -
        stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 ∂((Measure.pi P_i).prod P_a) ≤
    4 * α ^ 2 * (n : ℝ) * L ^ 2 *
      (avgVar σ / (2 * (n : ℝ)) + ‖globalGrad gradf (netAvg x)‖ ^ 2 +
        (L ^ 2 / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) := by
  let g_ζ : (∀ i, Ξ_i i) → ℝ := fun ζ ↦
    ‖stackedGrad gradf
        (oneTensor n
          (netAvg x - (α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))) -
      stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2
  have heq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      ‖stackedGrad gradf
          (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
            (stackedStocGrad stocGrad x ω.1) (mask ω.2)))) -
        stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2) =
      fun ω ↦ g_ζ ω.1 * (fun _ : Ξ_a ↦ (1 : ℝ)) ω.2 := by
    ext ω; dsimp only [g_ζ]
    rw [netAvg_fspdaSaPrimalStep α η γ hA0, mul_one]
    simp only [agentBlock_stackedStocGrad]
  rw [heq, integral_prod_mul g_ζ (fun _ : Ξ_a ↦ (1 : ℝ))]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have heq2 : g_ζ = fun ζ ↦
      ‖stackedGrad gradf
          (oneTensor n (netAvg (fspdaSaPrimalStep α η γ A x lam
            (stackedStocGrad stocGrad x ζ) 0))) -
        stackedGrad gradf (oneTensor n (netAvg x))‖ ^ 2 := by
    ext ζ; dsimp only [g_ζ]
    rw [netAvg_fspdaSaPrimalStep α η γ hA0]
    simp only [agentBlock_stackedStocGrad]
  rw [heq2]
  exact fspdaSa_update_err P_i hsmooth hvar hn hA0 α η γ x lam 0

private theorem integrable_globalObj_avg_step {n d : ℕ} {Ξ_i : Fin n → Type*}
    [∀ i, MeasurableSpace (Ξ_i i)]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hn : 0 < n)
    (α : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Integrable (fun ζ : ∀ i, Ξ_i i ↦
      globalObj f (netAvg x -
        (α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)))
      (Measure.pi P_i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hglob := hsmooth.hasLipschitzGrad_globalObj hn
  let avg_step : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin d) := fun ζ ↦
    netAvg x - (α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)
  have havg_int : Integrable avg_step (Measure.pi P_i) := by
    have heq : avg_step = fun ζ ↦ netAvg x - α • netAvg (stackedStocGrad stocGrad x ζ) := by
      ext ζ; dsimp only [avg_step]; rw [netAvg_stackedStocGrad, smul_smul, div_eq_mul_inv]
    rw [heq]
    exact (integrable_const _).sub ((integrable_netAvg_stackedStocGrad P_i hvar x).smul α)
  have hsum_norm_int : Integrable
      (fun ζ : ∀ i, Ξ_i i ↦ ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖)
      (Measure.pi P_i) :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi P_i i (hvar.2.1 i (agentBlock x i))).norm
  have hdom : Integrable (fun ζ : ∀ i, Ξ_i i ↦
      |f_star| + |globalObj f (netAvg x)| +
        (|α| * ‖globalGrad gradf (netAvg x)‖ / (n : ℝ)) *
          ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ +
        (L * α ^ 2 / (2 * (n : ℝ) ^ 2)) *
          ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2) (Measure.pi P_i) :=
    (((integrable_const _).add (integrable_const _)).add
      (hsum_norm_int.const_mul _)).add
      ((integrable_norm_sum_stocGrad_sq P_i hvar x).const_mul _)
  refine hdom.mono' (hglob.continuous.comp_aestronglyMeasurable havg_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ ↦ ?_)
  have hlow := hsmooth.le_globalObj hn (avg_step ζ)
  have hupp := hglob.apply_le_add_inner_add_div_norm_sq (netAvg x) (avg_step ζ)
  have hdiff : avg_step ζ - netAvg x =
      -((α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)) := by
    dsimp only [avg_step]; exact sub_sub_cancel_left _ _
  have hcs : |inner ℝ (globalGrad gradf (netAvg x)) (avg_step ζ - netAvg x)| ≤
      (|α| * ‖globalGrad gradf (netAvg x)‖ / (n : ℝ)) *
        ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ := by
    calc |inner ℝ (globalGrad gradf (netAvg x)) (avg_step ζ - netAvg x)|
        ≤ ‖globalGrad gradf (netAvg x)‖ * ‖avg_step ζ - netAvg x‖ :=
          abs_real_inner_le_norm _ _
      _ = (|α| * ‖globalGrad gradf (netAvg x)‖ / (n : ℝ)) *
            ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ := by
          rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_pos hn_pos]; ring
  have hsq : L / 2 * ‖avg_step ζ - netAvg x‖ ^ 2 =
      (L * α ^ 2 / (2 * (n : ℝ) ^ 2)) *
        ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hn_pos.ne']
  rw [Real.norm_eq_abs, abs_le]
  have h_in_le := (le_abs_self _).trans hcs
  have h_f0 := le_abs_self (globalObj f (netAvg x))
  have h_fs := neg_abs_le f_star
  have hnn_c1 : 0 ≤ (|α| * ‖globalGrad gradf (netAvg x)‖ / (n : ℝ)) *
      ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ := by positivity
  have hnn_c2 : 0 ≤ (L * α ^ 2 / (2 * (n : ℝ) ^ 2)) *
      ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 := by
    have := hsmooth.nonneg_L hn; positivity
  exact ⟨by linarith [abs_nonneg (globalObj f (netAvg x))],
    by linarith [abs_nonneg f_star, hupp, hsq]⟩

/-- Bochner integrability of the post-step global objective `globalObj f (netAvg x_next)` over
`(Measure.pi P_i).prod P_a`. -/
theorem integrable_fspdaSa_globalObj_next {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    (α η γ : ℝ) (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    Integrable (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      globalObj f (netAvg (fspdaSaPrimalStep α η γ A x lam
        (stackedStocGrad stocGrad x ω.1) (mask ω.2)))) ((Measure.pi P_i).prod P_a) := by
  have heq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      globalObj f (netAvg (fspdaSaPrimalStep α η γ A x lam
        (stackedStocGrad stocGrad x ω.1) (mask ω.2)))) =
      fun ω ↦ globalObj f (netAvg x -
        (α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ω.1 i)) := by
    ext ω; rw [netAvg_fspdaSaPrimalStep α η γ hA0]; simp only [agentBlock_stackedStocGrad]
  rw [heq]
  exact (integrable_globalObj_avg_step P_i hsmooth hvar hn α x).comp_fst P_a

/-- One-step conditional expectation descent inequality for the global objective
$F(\bar{\mathbf{x}})$ under `FSPDA-SA` over `Measure.pi P_i` when $0 \le \alpha$ and
$4 L \alpha \le 1$. -/
theorem fspdaSa_descent {n d : ℕ} {Ξ_i : Fin n → Type*} {E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : 4 * L * α ≤ 1) (η γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d))
    (ξ_a : E × Fin d → ℝ) :
    ∫ ζ : ∀ i, Ξ_i i,
      globalObj f (netAvg (fspdaSaPrimalStep α η γ A x lam
        (stackedStocGrad stocGrad x ζ) ξ_a)) ∂(Measure.pi P_i) ≤
    globalObj f (netAvg x) - (α / 4) * ‖globalGrad gradf (netAvg x)‖ ^ 2 +
      (3 * α * L ^ 2 / (4 * (n : ℝ))) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
      (α ^ 2 * L / (2 * (n : ℝ))) * avgVar σ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL_nn : 0 ≤ L := hsmooth.nonneg_L hn
  have hglob := hsmooth.hasLipschitzGrad_globalObj hn
  let x_next : (∀ i, Ξ_i i) → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ζ ↦ fspdaSaPrimalStep α η γ A x lam (stackedStocGrad stocGrad x ζ) ξ_a
  have havg_eq : ∀ ζ, netAvg (x_next ζ) =
      netAvg x - (α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i) := fun ζ ↦ by
    dsimp only [x_next]; rw [netAvg_fspdaSaPrimalStep α η γ hA0]
    simp only [agentBlock_stackedStocGrad]
  have hint_lhs : Integrable (fun ζ ↦ globalObj f (netAvg (x_next ζ))) (Measure.pi P_i) := by
    simp_rw [havg_eq]; exact integrable_globalObj_avg_step P_i hsmooth hvar hn α x
  have hsum_int : Integrable
      (fun ζ : ∀ i, Ξ_i i ↦ ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))
      (Measure.pi P_i) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi P_i i (hvar.2.1 i (agentBlock x i))
  have hsum_exp : ∫ ζ : ∀ i, Ξ_i i, (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))
      ∂(Measure.pi P_i) = ∑ i : Fin n, gradf i (agentBlock x i) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_eval_pi P_i i (hvar.2.1 i (agentBlock x i))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_eval_pi P_i i (hvar.2.1 i (agentBlock x i)), hvar.2.2.1 i _]
  have hpw : ∀ ζ, globalObj f (netAvg (x_next ζ)) ≤
      (globalObj f (netAvg x) -
        (α / (n : ℝ)) * inner ℝ (globalGrad gradf (netAvg x))
          (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))) +
      (α ^ 2 * L / (2 * (n : ℝ) ^ 2)) *
        ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 := fun ζ ↦ by
    have h1 := hglob.apply_le_add_inner_add_div_norm_sq (netAvg x) (netAvg (x_next ζ))
    have hdiff : netAvg (x_next ζ) - netAvg x =
        -((α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)) := by
      rw [havg_eq ζ, sub_sub_cancel_left]
    rw [hdiff, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hα0 hn_pos.le), mul_pow] at h1
    have hrew : L / 2 * ((α / (n : ℝ)) ^ 2 *
        ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2) =
        (α ^ 2 * L / (2 * (n : ℝ) ^ 2)) *
          ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  have hint_in : Integrable (fun ζ ↦
      (α / (n : ℝ)) * inner ℝ (globalGrad gradf (netAvg x))
        (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))) (Measure.pi P_i) :=
    ((innerSL ℝ (globalGrad gradf (netAvg x))).integrable_comp hsum_int).const_mul _
  have hint_sq : Integrable (fun ζ ↦
      (α ^ 2 * L / (2 * (n : ℝ) ^ 2)) *
        ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2) (Measure.pi P_i) :=
    (integrable_norm_sum_stocGrad_sq P_i hvar x).const_mul _
  have hint_sub : Integrable (fun ζ ↦
      globalObj f (netAvg x) -
        (α / (n : ℝ)) * inner ℝ (globalGrad gradf (netAvg x))
          (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))) (Measure.pi P_i) :=
    (integrable_const _).sub hint_in
  have hstep1 : ∫ ζ, globalObj f (netAvg (x_next ζ)) ∂(Measure.pi P_i) ≤
      globalObj f (netAvg x) -
        (α / (n : ℝ)) * inner ℝ (globalGrad gradf (netAvg x))
          (∑ i : Fin n, gradf i (agentBlock x i)) +
        (α ^ 2 * L / (2 * (n : ℝ) ^ 2)) *
          ∫ ζ, ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 ∂(Measure.pi P_i) := by
    calc ∫ ζ, globalObj f (netAvg (x_next ζ)) ∂(Measure.pi P_i)
        ≤ ∫ ζ, ((globalObj f (netAvg x) -
            (α / (n : ℝ)) * inner ℝ (globalGrad gradf (netAvg x))
              (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))) +
            (α ^ 2 * L / (2 * (n : ℝ) ^ 2)) *
              ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2) ∂(Measure.pi P_i) :=
          integral_mono hint_lhs (hint_sub.add hint_sq) hpw
      _ = globalObj f (netAvg x) -
            (α / (n : ℝ)) * inner ℝ (globalGrad gradf (netAvg x))
              (∑ i : Fin n, gradf i (agentBlock x i)) +
            (α ^ 2 * L / (2 * (n : ℝ) ^ 2)) *
              ∫ ζ, ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 ∂(Measure.pi P_i) := by
          rw [integral_add hint_sub hint_sq,
            integral_sub (integrable_const _) hint_in, integral_const, probReal_univ, one_smul,
            integral_const_mul, integral_const_mul]
          have hin_eq : ∫ ζ, inner ℝ (globalGrad gradf (netAvg x))
              (∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)) ∂(Measure.pi P_i) =
              inner ℝ (globalGrad gradf (netAvg x)) (∑ i : Fin n, gradf i (agentBlock x i)) := by
            simpa only [innerSL_apply_apply, hsum_exp] using
              (innerSL ℝ (globalGrad gradf (netAvg x))).integral_comp_comm hsum_int
          rw [hin_eq]
  have hinner_lb :
      (α / 2) * ‖globalGrad gradf (netAvg x)‖ ^ 2 -
        (α * L ^ 2 / (2 * (n : ℝ))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x ≤
      (α / (n : ℝ)) * inner ℝ (globalGrad gradf (netAvg x))
        (∑ i : Fin n, gradf i (agentBlock x i)) := by
    have h1 : (α / (n : ℝ)) * inner ℝ (globalGrad gradf (netAvg x))
          (∑ i : Fin n, gradf i (agentBlock x i)) =
        α * inner ℝ (globalGrad gradf (netAvg x)) (netAvg (stackedGrad gradf x)) := by
      rw [netAvg_stackedGrad, inner_smul_right]; ring
    rw [h1]
    have hpol : 2 * inner ℝ (globalGrad gradf (netAvg x)) (netAvg (stackedGrad gradf x)) =
        ‖globalGrad gradf (netAvg x)‖ ^ 2 + ‖netAvg (stackedGrad gradf x)‖ ^ 2 -
          ‖netAvg (stackedGrad gradf x) - globalGrad gradf (netAvg x)‖ ^ 2 := by
      linarith [norm_sub_sq_real (netAvg (stackedGrad gradf x)) (globalGrad gradf (netAvg x)),
        real_inner_comm (netAvg (stackedGrad gradf x)) (globalGrad gradf (netAvg x))]
    have hdev := hsmooth.norm_netAvg_stackedGrad_sub_globalGrad_sq_le hn x
    have hnn_avg := sq_nonneg ‖netAvg (stackedGrad gradf x)‖
    have h2 : ‖globalGrad gradf (netAvg x)‖ ^ 2 / 2 -
        (L ^ 2 / (2 * (n : ℝ))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x ≤
        inner ℝ (globalGrad gradf (netAvg x)) (netAvg (stackedGrad gradf x)) := by
      linarith [show (L ^ 2 / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x / 2 =
        (L ^ 2 / (2 * (n : ℝ))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x by ring]
    have hmul := mul_le_mul_of_nonneg_left h2 hα0
    linarith [show α * (‖globalGrad gradf (netAvg x)‖ ^ 2 / 2 -
        (L ^ 2 / (2 * (n : ℝ))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x) =
      (α / 2) * ‖globalGrad gradf (netAvg x)‖ ^ 2 -
        (α * L ^ 2 / (2 * (n : ℝ))) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x by ring]
  have hthird_ub :
      (α ^ 2 * L / (2 * (n : ℝ) ^ 2)) *
        ∫ ζ, ‖∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i)‖ ^ 2 ∂(Measure.pi P_i) ≤
      (α ^ 2 * L / (2 * (n : ℝ))) * avgVar σ +
        (α ^ 2 * L ^ 3 / (n : ℝ)) *
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
        α ^ 2 * L * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by
    rw [integral_norm_sum_stocGrad_sq_eq P_i hvar x]
    have hvar_sum : ∫ ζ,
        ‖∑ i : Fin n, (stocGrad i (agentBlock x i) (ζ i) - gradf i (agentBlock x i))‖ ^ 2
        ∂(Measure.pi P_i) ≤ (n : ℝ) * avgVar σ := by
      rw [mul_avgVar_eq_sum hn]; exact hvar.integral_norm_sum_stocGrad_sub_sq_le x
    have hdet := hsmooth.norm_sum_gradf_sq_le hn x
    have hmul := mul_le_mul_of_nonneg_left (add_le_add hvar_sum hdet)
      (by positivity : 0 ≤ α ^ 2 * L / (2 * (n : ℝ) ^ 2))
    exact hmul.trans_eq (by field_simp [hn_pos.ne']; ring)
  have hK_nn : 0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x :=
    matWeightedNormSq_nonneg_of_posSemidef (posSemidef_consensusMat n d) x
  have hgrad_coeff : α ^ 2 * L * ‖globalGrad gradf (netAvg x)‖ ^ 2 ≤
      (α / 4) * ‖globalGrad gradf (netAvg x)‖ ^ 2 := by
    have : α ^ 2 * L ≤ α / 4 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hK_coeff : (α * L ^ 2 / (2 * (n : ℝ)) + α ^ 2 * L ^ 3 / (n : ℝ)) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x ≤
      (3 * α * L ^ 2 / (4 * (n : ℝ))) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x := by
    refine mul_le_mul_of_nonneg_right ?_ hK_nn
    have hnum : α ^ 2 * L ^ 3 ≤ α * L ^ 2 / 4 := by
      calc α ^ 2 * L ^ 3 = (α * L) * (α * L ^ 2) := by ring
        _ ≤ (1 / 4) * (α * L ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hα0 (sq_nonneg L))
        _ = α * L ^ 2 / 4 := by ring
    have hdiv := div_le_div_of_nonneg_right hnum hn_pos.le
    linarith [show α * L ^ 2 / 4 / (n : ℝ) = α * L ^ 2 / (4 * (n : ℝ)) by ring,
      show α * L ^ 2 / (2 * (n : ℝ)) + α * L ^ 2 / (4 * (n : ℝ)) =
        3 * α * L ^ 2 / (4 * (n : ℝ)) by ring]
  linarith

/-- Product-measure version of `fspdaSa_descent` over `(Measure.pi P_i).prod P_a`. -/
theorem fspdaSa_descent_prod {n d : ℕ} {Ξ_i : Fin n → Type*} {Ξ_a E : Type*}
    [∀ i, MeasurableSpace (Ξ_i i)] [MeasurableSpace Ξ_a] [Fintype E] [DecidableEq E]
    (P_i : ∀ i, Measure (Ξ_i i)) [∀ i, IsProbabilityMeasure (P_i i)]
    (P_a : Measure Ξ_a) [IsProbabilityMeasure P_a]
    {L f_star : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {stocGrad : ∀ i, EuclideanSpace ℝ (Fin d) → Ξ_i i → EuclideanSpace ℝ (Fin d)}
    {σ : Fin n → ℝ} {A : Matrix (E × Fin d) (Fin n × Fin d) ℝ}
    {mask : Ξ_a → E × Fin d → ℝ}
    (hsmooth : IsSmoothLowerBounded L f_star f gradf)
    (hvar : HasBoundedGradVar P_i gradf stocGrad σ) (hn : 0 < n)
    (hA0 : ∀ y : EuclideanSpace ℝ (E × Fin d), netAvg (Aᵀ.toEuclideanLin y) = 0)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : 4 * L * α ≤ 1) (η γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (lam : EuclideanSpace ℝ (E × Fin d)) :
    ∫ ω : (∀ i, Ξ_i i) × Ξ_a,
      globalObj f (netAvg (fspdaSaPrimalStep α η γ A x lam
        (stackedStocGrad stocGrad x ω.1) (mask ω.2))) ∂((Measure.pi P_i).prod P_a) ≤
    globalObj f (netAvg x) - (α / 4) * ‖globalGrad gradf (netAvg x)‖ ^ 2 +
      (3 * α * L ^ 2 / (4 * (n : ℝ))) *
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (consensusMat n d)).weightedNormSq x +
      (α ^ 2 * L / (2 * (n : ℝ))) * avgVar σ := by
  let g_ζ : (∀ i, Ξ_i i) → ℝ := fun ζ ↦
    globalObj f (netAvg x - (α / (n : ℝ)) • ∑ i : Fin n, stocGrad i (agentBlock x i) (ζ i))
  have heq : (fun ω : (∀ i, Ξ_i i) × Ξ_a ↦
      globalObj f (netAvg (fspdaSaPrimalStep α η γ A x lam
        (stackedStocGrad stocGrad x ω.1) (mask ω.2)))) =
      fun ω ↦ g_ζ ω.1 * (fun _ : Ξ_a ↦ (1 : ℝ)) ω.2 := by
    ext ω; dsimp only [g_ζ]; rw [netAvg_fspdaSaPrimalStep α η γ hA0, mul_one]
    simp only [agentBlock_stackedStocGrad]
  rw [heq, integral_prod_mul g_ζ (fun _ : Ξ_a ↦ (1 : ℝ))]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  have heq2 : g_ζ = fun ζ ↦
      globalObj f (netAvg (fspdaSaPrimalStep α η γ A x lam
        (stackedStocGrad stocGrad x ζ) 0)) := by
    ext ζ; dsimp only [g_ζ]; rw [netAvg_fspdaSaPrimalStep α η γ hA0]
    simp only [agentBlock_stackedStocGrad]
  rw [heq2]
  exact fspdaSa_descent P_i hsmooth hvar hn hA0 hα0 hαL η γ x lam 0

end Papers.arxiv_2410_18774

end
