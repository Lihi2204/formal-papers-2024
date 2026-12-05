module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import Papers.arxiv_2408_00991.StochasticGradientDefs
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Filtration

import PaperLib.Probability.MonteCarlo.Ergodicity
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Probability.StochasticApproximation.StepSize
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Counterexamples to Literal Ergodic SGD and Poisson Equation Bounds

Formalization of the two counterexamples to literal readings of Proposition 2.1 (Section 2.2,
`\label{sgd}`) — both the stationary counterexample to marginal total-variation convergence and
the Doeblin-ergodic counterexample to `ℱ_{t-1}`-predictable random step sizes — together with the
geometric-ergodicity Poisson equation, Bertsekas–Tsitsiklis upcrossing lemma, and canonical Markov
chain bounds used for the repaired convergence theorem from Erhan Bayraktar and Ali D. Kara,
*Learning with Linear Function Approximations in Mean-Field Control*, `arXiv:2408.00991`
(JMLR 26 (2025), 1--38).

## Main declarations

- **Counterexample to marginal TV convergence**: `uniformBoolMeasure`,
  `isProbabilityMeasure_uniformBoolMeasure`, `invariant_id_uniformBoolMeasure`,
  `ce_hasLaw_markovChain`, `ce_tvDist_marginal_eq_zero`, `ceK`, `ceH`, `ceAlpha`,
  `prop_sgd_literal_counterexample`.
- **Counterexample to predictable random step sizes**: `h_rad`, `κ_bias`,
  `isMarkovKernel_κ_bias`, `invariant_κ_bias`, `isDoeblinMinorized_κ_bias`,
  `tvDist_pow_κ_bias_le`, `α_rand`, `v_rand`, `prop_sgd_random_alpha_counterexample`.
- **Step-size variation & Poisson equation**: `summable_abs_sub_succ_of_antitone`,
  `integrable_of_bounded`, `integralOp_pow_sub_integral_le`, `summable_integralOp_pow_of_erg`,
  `measurable_poissonSolution_of_erg`, `abs_poissonSolution_le_of_erg`,
  `poissonSolution_sub_integralOp_of_erg`.
- **Deterministic upcrossing & canonical Markov helpers**:
  `tendsto_zero_of_summable_mul_of_lip`, `condExp_eval_succ_markovChainLaw`,
  `measurable_sgdIter_canonical`, `exists_norm_bound_sgdIter`, `measurableSet_tendsto_real`,
  `abs_sgdStepLoss_sub_sgdPopLoss_le_of_erg`, `poissonQuad_bounds`.

## Source correspondence

Corresponds to `decentralized_mean_field_JMLR_final.tex`:
- Section 2.2 (`\label{sgd}`): `prop_sgd_literal_counterexample`,
  `prop_sgd_random_alpha_counterexample`.
- Appendix A (`\label{sgd_proof}`): Poisson equation bounds, `tendsto_zero_of_summable_mul_of_lip`,
  and canonical Markov chain regularity helpers.

## Formalization notes

- Literal Proposition 2.1 (`\label{sgd}`) assumes only marginal convergence
  `‖Pr(S_t ∈ ·) - π(·)‖_TV ≤ K ρ^t` rather than uniform geometric ergodicity
  `sup_s ‖(κ ^ t)(s, ·) - π‖_TV ≤ K ρ^t`. Under the literal marginal hypothesis, the stationary
  identity chain on `Bool` satisfies all hypotheses with `tvDist = 0`, while `G(v_t) → 1/2 > 1/4`
  and `G_t(v_t) → 1/2 > 1/4` everywhere (`prop_sgd_literal_counterexample`).
- Under a second literal reading allowing `ℱ_{t-1}`-predictable random step sizes `α_t` satisfying
  `∑ α_t = ∞` and `∑ α_t^2 < ∞` a.s., Proposition 2.1 fails even under Doeblin uniform geometric
  ergodicity (`IsDoeblinMinorized κ_bias (1 / 2) uniformBoolMeasure`): gating the step size on
  `S_{t-1} = true` biases the Markov conditional mean of `h_rad (S_t)` to `1 / 2 ≠ 0`, driving
  `G(v_t) → 5 / 4` and `G_t(v_t) → 5 / 4` almost surely while `min_v G(v) = G(0) = 1`
  (`prop_sgd_random_alpha_counterexample`).
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Topology

section CounterexampleLiteralProp21

/-- Uniform probability measure on `Bool`: `(1/2) δ_false + (1/2) δ_true`. -/
def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

/-- Definitional unfolding of `uniformBoolMeasure`. -/
theorem uniformBoolMeasure_def :
    uniformBoolMeasure = (1 / 2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) := by
  rfl

/-- `uniformBoolMeasure` is a probability measure. -/
instance isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  constructor
  simp only [uniformBoolMeasure_def, one_div, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
    Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

/-- `uniformBoolMeasure` is invariant under the identity kernel `Kernel.id`. -/
theorem invariant_id_uniformBoolMeasure :
    (Kernel.id : Kernel Bool Bool).Invariant uniformBoolMeasure :=
  Measure.id_comp

/-- Constant path process `t ↦ b` on `(Bool, uniformBoolMeasure)` has the canonical Markov chain
path law `markovChainLaw uniformBoolMeasure Kernel.id`. -/
theorem ce_hasLaw_markovChain :
    HasLaw (fun (b : Bool) (_ : ℕ) ↦ b)
      (markovChainLaw uniformBoolMeasure (Kernel.id : Kernel Bool Bool))
      uniformBoolMeasure := by
  refine (hasLaw_markovChainLaw_iff_prefixLaw_singleton uniformBoolMeasure
    (Kernel.id : Kernel Bool Bool) (X := fun (_ : ℕ) (b : Bool) ↦ b)
    (fun _ ↦ aemeasurable_id)).mpr fun n w ↦ ?_
  rw [prefixLaw_singleton_eq_measure
    (X := fun (_ : ℕ) (b : Bool) ↦ b) (fun _ ↦ aemeasurable_id)]
  by_cases hconst : ∀ i : Fin (n + 1), w i = w 0
  · have hset : {b : Bool | ∀ i : Fin (n + 1), b = w i} = {w 0} := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hb ↦ hb 0, fun hb i ↦ hb.trans (hconst i).symm⟩
    have hprod : ∏ i : Fin n, (Kernel.id : Kernel Bool Bool) (w i.castSucc) {w i.succ} = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        simp [Kernel.id_apply, hconst i.castSucc, hconst i.succ]
    rw [hset, hprod, mul_one]
  · have hset : {b : Bool | ∀ i : Fin (n + 1), b = w i} = ∅ := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      push Not at hconst
      obtain ⟨i, hi⟩ := hconst
      by_cases hb : b = w 0
      · exact ⟨i, fun hbi ↦ hi (hbi.symm.trans hb)⟩
      · exact ⟨0, hb⟩
    have hprod : ∏ i : Fin n, (Kernel.id : Kernel Bool Bool) (w i.castSucc) {w i.succ} = 0 := by
      push Not at hconst
      obtain ⟨i, hi⟩ := hconst
      have hex : ∃ j : Fin n, w j.castSucc ≠ w j.succ := by
        by_contra hall
        push Not at hall
        have hall' : ∀ m : ℕ, (hm : m < n + 1) → w ⟨m, hm⟩ = w 0 := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ih =>
            intro hm
            have hm' : m < n := Nat.lt_of_succ_lt_succ hm
            exact (hall ⟨m, hm'⟩).symm.trans (ih (Nat.lt_succ_of_lt hm'))
        exact hi (hall' i.1 i.2)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [Kernel.id_apply, hj.symm]
    rw [hset, measure_empty, hprod, mul_zero]

/-- Marginal laws of `markovChainLaw uniformBoolMeasure Kernel.id` equal `uniformBoolMeasure` at
all times `t`, so the marginal total variation distance is identically zero. -/
theorem ce_tvDist_marginal_eq_zero (t : ℕ) :
    tvDist ((markovChainLaw uniformBoolMeasure (Kernel.id : Kernel Bool Bool)).map
      (fun w ↦ w t)) uniformBoolMeasure = 0 := by
  rw [Measure.markovChainLaw_map_eval, invariant_id_uniformBoolMeasure.pow_comp t, tvDist_self]

/-- Counterexample feature vector `ceK _ = !₂[1]` in `EuclideanSpace ℝ (Fin 1)`. -/
def ceK (_ : Bool) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

/-- Definitional unfolding of `ceK`. -/
theorem ceK_def (b : Bool) : ceK b = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by rfl

/-- Counterexample target `ceH false = 0`, `ceH true = 1`. -/
def ceH (b : Bool) : ℝ := if b then 1 else 0

/-- Definitional unfolding of `ceH`. -/
theorem ceH_def (b : Bool) : ceH b = if b then 1 else 0 := by rfl

/-- Counterexample step size `α_t = 1 / (4 * (t + 1))`. -/
def ceAlpha (t : ℕ) : ℝ := 1 / (4 * ((t : ℝ) + 1))

/-- Definitional unfolding of `ceAlpha`. -/
theorem ceAlpha_def (t : ℕ) : ceAlpha t = 1 / (4 * ((t : ℝ) + 1)) := by rfl

private lemma ceK_inner (v : EuclideanSpace ℝ (Fin 1)) (b : Bool) : ⟪ceK b, v⟫_ℝ = v 0 := by
  simp [ceK, PiLp.inner_apply]

private lemma uniformBoolMeasure_integral (f : Bool → ℝ) :
    ∫ b, f b ∂uniformBoolMeasure = (1 / 2 : ℝ) * (f false + f true) := by
  rw [integral_fintype Integrable.of_finite]
  simp [uniformBoolMeasure, Measure.real]
  ring

private lemma ce_popLoss_formula (v : EuclideanSpace ℝ (Fin 1)) :
    sgdPopLoss ceK ceH uniformBoolMeasure v = (v 0 - 1 / 2) ^ 2 + 1 / 4 := by
  rw [sgdPopLoss_def, uniformBoolMeasure_integral]
  simp only [sgdQuadLoss_apply, ceK_inner, ceH, Bool.false_eq_true, ↓reduceIte, sub_zero]
  ring

private lemma ce_iter_false (t : ℕ) :
    sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t false = 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp [sgdIter_succ, ih, ceH]

private lemma ce_iter_true_coord (t : ℕ) :
    (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t true) 0 - 1 =
      -(∏ j ∈ Finset.range t, (1 - 2 * ceAlpha j)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sgdIter_succ, Finset.prod_range_succ]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceK_inner, ceH, ↓reduceIte]
    have hceK : ceK true 0 = 1 := rfl
    rw [hceK, mul_one]
    calc (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t true).ofLp 0 -
          ceAlpha t * (2 * ((sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t true).ofLp 0 - 1)) - 1
        = ((sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t true).ofLp 0 - 1) *
            (1 - 2 * ceAlpha t) := by ring
      _ = -(∏ j ∈ Finset.range t, (1 - 2 * ceAlpha j)) * (1 - 2 * ceAlpha t) := by rw [ih]
      _ = -((∏ j ∈ Finset.range t, (1 - 2 * ceAlpha j)) * (1 - 2 * ceAlpha t)) := by ring

private lemma ceAlpha_isRobbinsMonro : IsRobbinsMonroStepSize ceAlpha := by
  have heq : ceAlpha = fun t : ℕ ↦ (1 / 4 : ℝ) * (1 / ((t : ℝ) + 1)) := by
    ext t; simp [ceAlpha]; ring
  rw [heq]
  exact isRobbinsMonroStepSize_one_div_succ.const_mul (by norm_num)

/-- Counterexample showing that marginal total-variation convergence of a Markov chain is
insufficient for stochastic gradient descent convergence: on `(Bool, uniformBoolMeasure, Kernel.id)`
with `ceK, ceH, ceAlpha`, all marginal hypotheses hold (including `HasLaw`, `Kernel.id.Invariant`,
marginal TV distance `0 ≤ 1 * (1/2)^t`, uniform bounds `‖k‖ ≤ 1, |h| ≤ 1`, and Robbins–Monro
step sizes), and `min_v G(v) = G(v^*) = 1/4`, yet on every outcome `b : Bool`,
`G(v_t(b)) → 1/2 > 1/4` and `G_t(v_t(b)) → 1/2 > 1/4`. -/
theorem prop_sgd_literal_counterexample :
    let vStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
    HasLaw (fun (b : Bool) (_ : ℕ) ↦ b)
        (markovChainLaw uniformBoolMeasure (Kernel.id : Kernel Bool Bool))
        uniformBoolMeasure ∧
      (Kernel.id : Kernel Bool Bool).Invariant uniformBoolMeasure ∧
      (∀ t : ℕ, tvDist ((markovChainLaw uniformBoolMeasure (Kernel.id : Kernel Bool Bool)).map
        (fun w ↦ w t)) uniformBoolMeasure ≤ 1 * (1 / 2 : ℝ) ^ t) ∧
      (∀ s, ‖ceK s‖ ≤ 1) ∧
      (∀ s, |ceH s| ≤ 1) ∧
      (∀ t, 0 ≤ ceAlpha t) ∧
      ¬ Summable ceAlpha ∧
      Summable (fun t ↦ ceAlpha t ^ 2) ∧
      (∀ v, sgdPopLoss ceK ceH uniformBoolMeasure vStar ≤ sgdPopLoss ceK ceH uniformBoolMeasure v) ∧
      sgdPopLoss ceK ceH uniformBoolMeasure vStar = 1 / 4 ∧
      (∀ b : Bool, Tendsto (fun t ↦ sgdPopLoss ceK ceH uniformBoolMeasure
        (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t b)) atTop (𝓝 (1 / 2))) ∧
      (∀ b : Bool, Tendsto (fun t ↦ sgdStepLoss ceK ceH uniformBoolMeasure (fun _ b ↦ b) t
        (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t b)) atTop (𝓝 (1 / 2))) ∧
      ¬ (∀ᵐ b ∂uniformBoolMeasure, Tendsto (fun t ↦ sgdStepLoss ceK ceH uniformBoolMeasure
        (fun _ b ↦ b) t (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t b)) atTop
        (𝓝 (sgdPopLoss ceK ceH uniformBoolMeasure vStar))) := by
  dsimp only
  have hK1 : ∀ s, ‖ceK s‖ ≤ 1 := fun s ↦ by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp [ceK]
  have hH1 : ∀ s, |ceH s| ≤ 1 := fun s ↦ by cases s <;> norm_num [ceH]
  have hvStar_min : ∀ v, sgdPopLoss ceK ceH uniformBoolMeasure
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) ≤
      sgdPopLoss ceK ceH uniformBoolMeasure v := fun v ↦ by
    rw [ce_popLoss_formula, ce_popLoss_formula]
    have hv0 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) 0 = 1 / 2 := rfl
    rw [hv0, sub_self, zero_pow two_ne_zero, zero_add]
    linarith [sq_nonneg (v 0 - 1 / 2)]
  have hvStar_val : sgdPopLoss ceK ceH uniformBoolMeasure
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) = 1 / 4 := by
    rw [ce_popLoss_formula]
    have hv0 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) 0 = 1 / 2 := rfl
    rw [hv0]; norm_num
  have hstep_eq : ∀ t v, sgdStepLoss ceK ceH uniformBoolMeasure (fun _ b ↦ b) t v =
      sgdPopLoss ceK ceH uniformBoolMeasure v := fun _ _ ↦ by
    rw [sgdStepLoss_def, sgdPopLoss_def]
  have hprod_zero : Tendsto (fun t ↦ ∏ j ∈ Finset.range t, (1 - 2 * ceAlpha j)) atTop (𝓝 0) := by
    have hIco : (fun t ↦ ∏ j ∈ Finset.range t, (1 - 2 * ceAlpha j)) =
        fun t ↦ ∏ j ∈ Finset.Ico 0 t, (1 - 2 * ceAlpha j) := by
      ext t; simp [Nat.Ico_zero_eq_range]
    rw [hIco]
    refine tendsto_prod_one_sub_mul_zero ceAlpha_isRobbinsMonro.nonneg
      ceAlpha_isRobbinsMonro.not_summable (c := 2) zero_lt_two (m := 0) fun k _ ↦ ?_
    simp only [ceAlpha]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc 2 * (1 / (4 * ((k : ℝ) + 1))) = 1 / (2 * ((k : ℝ) + 1)) := by field_simp; ring
      _ ≤ 1 / (2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have hpop_conv : ∀ b : Bool, Tendsto (fun t ↦ sgdPopLoss ceK ceH uniformBoolMeasure
      (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t b)) atTop (𝓝 (1 / 2)) := by
    intro b
    cases b
    · have heq : (fun t ↦ sgdPopLoss ceK ceH uniformBoolMeasure
          (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t false)) = fun _ ↦ (1 / 2 : ℝ) := by
        ext t
        rw [ce_iter_false, ce_popLoss_formula]
        simp only [PiLp.zero_apply, zero_sub]
        norm_num
      rw [heq]; exact tendsto_const_nhds
    · have heq : (fun t ↦ sgdPopLoss ceK ceH uniformBoolMeasure
          (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t true)) =
          fun t ↦ ((1 - ∏ j ∈ Finset.range t, (1 - 2 * ceAlpha j)) - 1 / 2) ^ 2 + 1 / 4 := by
        ext t
        rw [ce_popLoss_formula]
        have hc := ce_iter_true_coord t
        rw [show (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t true) 0 =
            1 - ∏ j ∈ Finset.range t, (1 - 2 * ceAlpha j) by linarith]
      rw [heq]
      have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hprod_zero).sub
        (tendsto_const_nhds (x := (1 / 2 : ℝ)))).pow 2 |>.add
          (tendsto_const_nhds (x := (1 / 4 : ℝ)))
      convert hlim using 2
      norm_num
  have hnot_ae : ¬ (∀ᵐ b ∂uniformBoolMeasure, Tendsto (fun t ↦ sgdStepLoss ceK ceH
      uniformBoolMeasure (fun _ b ↦ b) t (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t b))
      atTop (𝓝 (sgdPopLoss ceK ceH uniformBoolMeasure
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))))) := by
    intro hae
    obtain ⟨b, hb⟩ := hae.exists
    have hb1 : Tendsto (fun t ↦ sgdStepLoss ceK ceH uniformBoolMeasure (fun _ b ↦ b) t
        (sgdIter ceK ceH ceAlpha (fun _ b ↦ b) 0 t b)) atTop (𝓝 (1 / 2)) := by
      simpa only [hstep_eq] using hpop_conv b
    have heq := tendsto_nhds_unique hb hb1
    rw [hvStar_val] at heq
    norm_num at heq
  refine ⟨ce_hasLaw_markovChain, invariant_id_uniformBoolMeasure, fun t ↦ ?_, hK1, hH1,
    ceAlpha_isRobbinsMonro.nonneg, ceAlpha_isRobbinsMonro.not_summable,
    ceAlpha_isRobbinsMonro.summable_sq, hvStar_min, hvStar_val, hpop_conv,
    fun b ↦ by simpa only [hstep_eq] using hpop_conv b, hnot_ae⟩
  rw [ce_tvDist_marginal_eq_zero t]
  positivity

end CounterexampleLiteralProp21

/-- Any nonnegative antitone step-size sequence has summable consecutive differences
`∑ t, |α (t + 1) - α t| < ∞`. -/
theorem summable_abs_sub_succ_of_antitone {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t)
    (hα_anti : Antitone α) :
    Summable (fun t ↦ |α (t + 1) - α t|) := by
  have heq : (fun t ↦ |α (t + 1) - α t|) = fun t ↦ α t - α (t + 1) := by
    ext t
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hα_anti (Nat.le_succ t)))]
  rw [heq]
  refine summable_of_sum_range_le (fun t ↦ sub_nonneg.mpr (hα_anti (Nat.le_succ t)))
    (c := α 0) fun n ↦ ?_
  rw [Finset.sum_range_sub' α n]
  linarith [hα_nn n]

section ErgodicPoisson

variable {S : Type*} [MeasurableSpace S]

/-- Any measurable uniformly bounded real-valued function is integrable with respect to any finite
measure. -/
theorem integrable_of_bounded {μ : Measure S} [IsFiniteMeasure μ] {f : S → ℝ} {M : ℝ}
    (hf : Measurable f) (hf_bdd : ∀ s, |f s| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hf_bdd s)

/-- Geometric bound on centered iterated kernel integral operators under uniform geometric
ergodicity `tvDist ((κ ^ t) s) π ≤ K * ρ ^ t`. -/
theorem integralOp_pow_sub_integral_le {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] {K ρ : ℝ}
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {f : S → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M) (hf_bdd : ∀ s, |f s| ≤ M)
    (m : ℕ) (s : S) :
    |(κ ^ m).integralOp (fun y ↦ f y - ∫ z, f z ∂π) s| ≤ M * K * ρ ^ m := by
  have hsub : (κ ^ m).integralOp (fun y ↦ f y - ∫ z, f z ∂π) s =
      ∫ y, f y ∂((κ ^ m) s) - ∫ z, f z ∂π := by
    rw [Kernel.integralOp_apply,
      integral_sub (integrable_of_bounded hf hf_bdd) (integrable_const _)]
    simp [probReal_univ]
  rw [hsub, mul_assoc]
  exact (abs_integral_sub_integral_le_mul_tvDist hf hf_bdd).trans
    (mul_le_mul_of_nonneg_left (herg m s) hM)

/-- Summability of the centered iterated kernel integral operators `(κ ^ m).integralOp (f - ∫ f dπ)`
under uniform geometric ergodicity with `0 ≤ ρ < 1`. -/
theorem summable_integralOp_pow_of_erg {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] {K ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {f : S → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M) (hf_bdd : ∀ s, |f s| ≤ M) (s : S) :
    Summable fun m : ℕ ↦ (κ ^ m).integralOp (fun y ↦ f y - ∫ z, f z ∂π) s :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (M * K))
    fun m ↦ by
      simpa only [Real.norm_eq_abs] using
        integralOp_pow_sub_integral_le herg hf hM hf_bdd m s

/-- Measurability of the Poisson solution `κ.poissonSolution π f` for bounded measurable `f` under
uniform geometric ergodicity with `0 ≤ ρ < 1`. -/
theorem measurable_poissonSolution_of_erg {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] {K ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {f : S → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M) (hf_bdd : ∀ s, |f s| ≤ M) :
    Measurable (κ.poissonSolution π f) :=
  measurable_of_tendsto_metrizable
    (f := fun N s ↦ ∑ m ∈ Finset.range N, (κ ^ m).integralOp (fun y ↦ f y - ∫ z, f z ∂π) s)
    (fun _ ↦ Finset.measurable_sum _ fun m _ ↦
      (κ ^ m).measurable_integralOp (hf.sub measurable_const))
    (tendsto_pi_nhds.mpr fun s ↦ by
      rw [Kernel.poissonSolution_apply]
      exact (summable_integralOp_pow_of_erg hρ0 hρ1 herg hf hM hf_bdd s).hasSum.tendsto_sum_nat)

/-- Uniform bound `|κ.poissonSolution π f s| ≤ M * K / (1 - ρ)` for bounded measurable `f` under
uniform geometric ergodicity with `0 ≤ ρ < 1`. -/
theorem abs_poissonSolution_le_of_erg {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] {K ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {f : S → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M) (hf_bdd : ∀ s, |f s| ≤ M) (s : S) :
    |κ.poissonSolution π f s| ≤ M * K / (1 - ρ) := by
  have hsum := summable_integralOp_pow_of_erg hρ0 hρ1 herg hf hM hf_bdd s
  calc |κ.poissonSolution π f s|
      = ‖∑' m : ℕ, (κ ^ m).integralOp (fun y ↦ f y - ∫ z, f z ∂π) s‖ := by
        rw [Kernel.poissonSolution_apply, Real.norm_eq_abs]
    _ ≤ ∑' m : ℕ, ‖(κ ^ m).integralOp (fun y ↦ f y - ∫ z, f z ∂π) s‖ :=
        norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' m : ℕ, (M * K) * ρ ^ m := hsum.norm.tsum_le_tsum
        (fun m ↦ by
          simpa only [Real.norm_eq_abs] using
            integralOp_pow_sub_integral_le herg hf hM hf_bdd m s)
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (M * K))
    _ = M * K / (1 - ρ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]

/-- Discrete Poisson equation `(I - P) g = f - ∫ f dπ` for `g = κ.poissonSolution π f` under
uniform geometric ergodicity with `0 ≤ ρ < 1`. -/
theorem poissonSolution_sub_integralOp_of_erg {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] {K ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {f : S → ℝ} {M : ℝ} (hf : Measurable f) (hM : 0 ≤ M) (hf_bdd : ∀ s, |f s| ≤ M) (s : S) :
    κ.poissonSolution π f s - κ.integralOp (κ.poissonSolution π f) s = f s - ∫ y, f y ∂π := by
  have hf₀_meas : Measurable (fun y ↦ f y - ∫ z, f z ∂π) := hf.sub measurable_const
  have hf₀_bdd (y : S) : |f y - ∫ z, f z ∂π| ≤ M + |∫ z, f z ∂π| :=
    (abs_sub _ _).trans (add_le_add (hf_bdd y) le_rfl)
  have hint_n (m : ℕ) :
      Integrable (fun y ↦ (κ ^ m).integralOp (fun z ↦ f z - ∫ w, f w ∂π) y) (κ s) :=
    integrable_of_bounded ((κ ^ m).measurable_integralOp hf₀_meas)
      (integralOp_pow_sub_integral_le herg hf hM hf_bdd m)
  have hsum_int : Summable fun m ↦
      ∫ y, ‖(κ ^ m).integralOp (fun z ↦ f z - ∫ w, f w ∂π) y‖ ∂(κ s) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ (integral_mono (hint_n m).norm (integrable_const _) fun y ↦ by
        simpa only [Real.norm_eq_abs] using
          integralOp_pow_sub_integral_le herg hf hM hf_bdd m y).trans_eq
        (by simp [probReal_univ]))
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (M * K))
  have hPg : κ.integralOp (κ.poissonSolution π f) s =
      ∑' m : ℕ, (κ ^ (m + 1)).integralOp (fun y ↦ f y - ∫ z, f z ∂π) s := by
    rw [Kernel.integralOp_apply, Kernel.poissonSolution_def]
    rw [integral_tsum (fun m ↦ (hint_n m).aestronglyMeasurable) (by
      simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_n _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_int]
      exact ENNReal.ofReal_ne_top)]
    exact tsum_congr fun m ↦ by
      rw [← Kernel.integralOp_apply]
      exact (Kernel.integralOp_pow_succ κ hf₀_meas hf₀_bdd m s).symm
  rw [Kernel.poissonSolution_apply,
    (summable_integralOp_pow_of_erg hρ0 hρ1 herg hf hM hf_bdd s).tsum_eq_zero_add, hPg,
    Kernel.integralOp_pow_zero κ hf₀_meas s]
  ring

end ErgodicPoisson

section BertsekasTsitsiklisStep

/-- Deterministic Bertsekas–Tsitsiklis upcrossing lemma: a nonnegative sequence `δ` with
`|δ (t + 1) - δ t| ≤ C * α t` and `∑ t, α t * δ t < ∞` for a nonnegative non-summable
step-size sequence `α t → 0` must converge to `0`. -/
theorem tendsto_zero_of_summable_mul_of_lip {α δ : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hα0 : ∀ t, 0 ≤ α t) (hα_nsum : ¬ Summable α)
    (hα_zero : Tendsto α atTop (𝓝 0)) (hδ0 : ∀ t, 0 ≤ δ t)
    (hδ_lip : ∀ t, |δ (t + 1) - δ t| ≤ C * α t) (hsum : Summable (fun t ↦ α t * δ t)) :
    Tendsto δ atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε₂, hε₂, hfreq⟩ := hnot
  let ε : ℝ := ε₂ / 2
  have hε : 0 < ε := half_pos hε₂
  have hfreq' : ∀ N, ∃ n ≥ N, 2 * ε ≤ δ n := fun N ↦ by
    obtain ⟨n, hn, hdist⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ0 n)] at hdist
    dsimp only [ε]; linarith
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have hconst : ∀ t, δ t = δ 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have hle := hδ_lip t
        rw [zero_mul] at hle
        linarith [abs_nonpos_iff.mp hle, ih]
    obtain ⟨n, _, hn⟩ := hfreq' 0
    have hδ0_pos : 2 * ε ≤ δ 0 := by rwa [hconst n] at hn
    apply hα_nsum
    refine Summable.of_nonneg_of_le hα0 (fun t ↦ ?_) (hsum.mul_left (2 * ε)⁻¹)
    calc α t = (2 * ε)⁻¹ * (α t * (2 * ε)) := by field_simp [hε.ne']
      _ ≤ (2 * ε)⁻¹ * (α t * δ t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by rw [hconst t]; exact hδ0_pos) (hα0 t))
          (by positivity)
  · have hCα_zero : Tendsto (fun t ↦ C * α t) atTop (𝓝 0) := by
      simpa only [mul_zero] using hα_zero.const_mul C
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hCα_zero.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat
      (ε ^ 2 / (4 * C)) (by positivity)
    let K : ℕ := max N₀ N₁
    have hex_small : ∃ m ≥ K, δ m < ε := by
      by_contra hno
      push Not at hno
      apply hα_nsum
      rw [← summable_nat_add_iff K]
      refine Summable.of_nonneg_of_le (fun j ↦ hα0 (j + K)) (fun j ↦ ?_)
        (((summable_nat_add_iff K).mpr hsum).mul_left ε⁻¹)
      calc α (j + K) = ε⁻¹ * (α (j + K) * ε) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * (α (j + K) * δ (j + K)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hno (j + K) (Nat.le_add_left K j)) (hα0 (j + K)))
            (by positivity)
    obtain ⟨m, hmK, hm_lt⟩ := hex_small
    obtain ⟨n, hnm, hn_ge⟩ := hfreq' m
    have hmn_lt : m < n := by
      rcases lt_or_eq_of_le hnm with hlt | rfl
      · exact hlt
      · linarith
    let S_low : Finset ℕ := (Finset.Ico m n).filter (fun j ↦ δ j < ε)
    have hS_ne : S_low.Nonempty :=
      ⟨m, Finset.mem_filter.mpr ⟨Finset.left_mem_Ico.mpr hmn_lt, hm_lt⟩⟩
    let m' : ℕ := S_low.max' hS_ne
    have hm'_mem : m' ∈ S_low := Finset.max'_mem S_low hS_ne
    have hm'_ico := (Finset.mem_filter.mp hm'_mem).1
    have hm'_lt_n : m' < n := (Finset.mem_Ico.mp hm'_ico).2
    have hm'_ge_m : m ≤ m' := (Finset.mem_Ico.mp hm'_ico).1
    have hm'_val : δ m' < ε := (Finset.mem_filter.mp hm'_mem).2
    have hge_ico : ∀ j ∈ Finset.Ico (m' + 1) n, ε ≤ δ j := by
      intro j hj
      have hj_lo := (Finset.mem_Ico.mp hj).1
      have hj_hi := (Finset.mem_Ico.mp hj).2
      by_contra hj_lt
      push Not at hj_lt
      have hj_mem : j ∈ S_low := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, hj_hi⟩, hj_lt⟩
      have hle := Finset.le_max' S_low j hj_mem
      omega
    have htele : δ n - δ m' = ∑ j ∈ Finset.Ico m' n, (δ (j + 1) - δ j) := by
      rw [Finset.sum_Ico_eq_sub _ hm'_lt_n.le, Finset.sum_range_sub δ n,
        Finset.sum_range_sub δ m']
      ring
    have hstep_sum : δ n - δ m' ≤ C * α m' + C * ∑ j ∈ Finset.Ico (m' + 1) n, α j := by
      calc δ n - δ m' = ∑ j ∈ Finset.Ico m' n, (δ (j + 1) - δ j) := htele
        _ ≤ ∑ j ∈ Finset.Ico m' n, C * α j :=
            Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hδ_lip j)
        _ = C * α m' + ∑ j ∈ Finset.Ico (m' + 1) n, C * α j :=
            Finset.sum_eq_sum_Ico_succ_bot hm'_lt_n _
        _ = C * α m' + C * ∑ j ∈ Finset.Ico (m' + 1) n, α j := by rw [← Finset.mul_sum]
    have hm'_N0 : C * α m' ≤ ε / 2 := hN₀ m' (by omega)
    have hsum_α_ge : ε / 2 ≤ C * ∑ j ∈ Finset.Ico (m' + 1) n, α j := by linarith
    have hsum_prod_ge : ε ^ 2 / (2 * C) ≤ ∑ j ∈ Finset.Ico (m' + 1) n, α j * δ j := by
      have h1 : ε * ∑ j ∈ Finset.Ico (m' + 1) n, α j ≤
          ∑ j ∈ Finset.Ico (m' + 1) n, α j * δ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj ↦ by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hge_ico j hj) (hα0 j)
      have h2 : ε ^ 2 / (2 * C) ≤ ε * ∑ j ∈ Finset.Ico (m' + 1) n, α j := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C)]
        nlinarith
      exact h2.trans h1
    have htail_lt : ∑ j ∈ Finset.Ico (m' + 1) n, α j * δ j < ε ^ 2 / (2 * C) := by
      have hIco_eq : ∑ j ∈ Finset.Ico (m' + 1) n, α j * δ j =
          (∑ j ∈ Finset.range n, α j * δ j) - (∑ j ∈ Finset.range (m' + 1), α j * δ j) :=
        Finset.sum_Ico_eq_sub _ hm'_lt_n
      have hd1 := hN₁ n (by omega)
      have hd2 := hN₁ (m' + 1) (by omega)
      rw [Real.dist_eq] at hd1 hd2
      have h1 := (abs_lt.mp hd1).2
      have h2 := (abs_lt.mp hd2).1
      have hhalf : ε ^ 2 / (4 * C) + ε ^ 2 / (4 * C) = ε ^ 2 / (2 * C) := by ring
      linarith
    linarith

end BertsekasTsitsiklisStep

section CanonicalSGDHelpers

variable {S : Type*} [MeasurableSpace S] {d : ℕ}

/-- One-step Markov conditional expectation on canonical path space for a bounded measurable
observable `ψ`. -/
theorem condExp_eval_succ_markovChainLaw {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    (κ : Kernel S S) [IsMarkovKernel κ] {ψ : S → ℝ} {B : ℝ}
    (hψ : Measurable ψ) (hψ_bdd : ∀ s, |ψ s| ≤ B) (t : ℕ) :
    (markovChainLaw μ₀ κ)[fun x ↦ ψ (x (t + 1)) | Filtration.piLE t] =ᵐ[markovChainLaw μ₀ κ]
      fun x ↦ κ.integralOp ψ (x t) := by
  have hint : Integrable (fun y : ℕ → S ↦ ψ (y 1))
      (markovChainLaw ((κ ^ t : Kernel S S) ∘ₘ μ₀) κ) :=
    Integrable.of_bound (hψ.comp (measurable_pi_apply 1)).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd (y 1))
  have hce := Measure.condExp_shift_iterate_markovChainLaw μ₀ κ t hint
  rw [show (fun x : ℕ → S ↦ ψ (((shift S)^[t] x) 1)) = fun x ↦ ψ (x (t + 1)) by
    ext x; rw [shift_iterate_apply, Nat.add_comm]] at hce
  refine hce.trans (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hmap := Measure.markovChainLaw_map_eval (Measure.dirac (x t)) κ 1
  rw [pow_one, Measure.dirac_bind κ.measurable] at hmap
  rw [Kernel.integralOp_apply, ← hmap, integral_map (measurable_pi_apply 1).aemeasurable
    hψ.aestronglyMeasurable]

/-- Adaptedness of the canonical-path SGD iterate `v_{t+1}` with respect to `Filtration.piLE t`. -/
theorem measurable_sgdIter_canonical {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h) (α : ℕ → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t, Measurable[Filtration.piLE t] (sgdIter k h α (fun n (x : ℕ → S) ↦ x n) v₀ (t + 1)) := by
  have hstep : ∀ (m : MeasurableSpace (ℕ → S)) (f : (ℕ → S) → EuclideanSpace ℝ (Fin d))
      (g : (ℕ → S) → S) (a : ℝ), Measurable[m] f → Measurable[m] g →
      Measurable[m] (fun x ↦ f x - a • ((2 * (⟪k (g x), f x⟫_ℝ - h (g x))) • k (g x))) := by
    intro m f g a hf hg
    have hkg : Measurable[m] (fun x ↦ k (g x)) := hk_meas.comp hg
    have hhg : Measurable[m] (fun x ↦ h (g x)) := hh_meas.comp hg
    have hin : Measurable[m] (fun x ↦ ⟪k (g x), f x⟫_ℝ) :=
      (continuous_inner (𝕜 := ℝ)).measurable.comp (hkg.prodMk hf)
    have hsc : Measurable[m] (fun x ↦ 2 * (⟪k (g x), f x⟫_ℝ - h (g x))) :=
      measurable_const.mul (hin.sub hhg)
    exact hf.sub (Measurable.const_smul (hsc.smul hkg) a)
  intro t
  induction t with
  | zero =>
    have hfun : sgdIter k h α (fun n (x : ℕ → S) ↦ x n) v₀ (0 + 1) = fun x ↦
        v₀ - α 0 • ((2 * (⟪k (x 0), v₀⟫_ℝ - h (x 0))) • k (x 0)) := by
      funext x; rw [sgdIter_succ, sgdIter_zero]
    rw [hfun]
    exact hstep _ _ _ (α 0) measurable_const (Filtration.adapted_piLE 0)
  | succ t ih =>
    have hfun : sgdIter k h α (fun n (x : ℕ → S) ↦ x n) v₀ (t + 1 + 1) = fun x ↦
        sgdIter k h α (fun n x ↦ x n) v₀ (t + 1) x -
          α (t + 1) • ((2 * (⟪k (x (t + 1)), sgdIter k h α (fun n x ↦ x n) v₀ (t + 1) x⟫_ℝ -
            h (x (t + 1)))) • k (x (t + 1))) := by
      funext x; rw [sgdIter_succ]
    rw [hfun]
    exact hstep _ _ _ (α (t + 1)) (ih.mono (Filtration.piLE.mono t.le_succ) le_rfl)
      (Filtration.adapted_piLE (t + 1))

/-- Measurability of the convergence event `{ω | Tendsto (fun t ↦ f t ω) atTop (𝓝 c)}` for a
sequence of measurable real-valued functions. -/
theorem measurableSet_tendsto_real {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} (hf : ∀ t, Measurable (f t)) (c : ℝ) :
    MeasurableSet {ω : Ω | Tendsto (fun t ↦ f t ω) atTop (𝓝 c)} := by
  have heq : {ω : Ω | Tendsto (fun t ↦ f t ω) atTop (𝓝 c)} =
      ⋂ n : ℕ, ⋃ N : ℕ, ⋂ (t : ℕ) (_ : N ≤ t), {ω | |f t ω - c| < ((n : ℝ) + 1)⁻¹} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Metric.tendsto_atTop, Real.dist_eq, Set.mem_iInter,
      Set.mem_iUnion]
    refine ⟨fun h n ↦ h _ (by positivity), fun h ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h n
    exact ⟨N, fun t ht ↦ (hN t ht).trans (by simpa only [one_div] using hn)⟩
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (continuous_abs.measurable.comp ((hf t).sub measurable_const))
        measurable_const

/-- Uniform geometric bound on `|G_t(v) - G(v)|` for the canonical Markov chain path law under
uniform geometric ergodicity. -/
theorem abs_sgdStepLoss_sub_sgdPopLoss_le_of_erg {μ₀ π : Measure S}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ]
    {K ρ : ℝ} (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    |sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t v - sgdPopLoss k h π v| ≤
      (max B_k 0 * ‖v‖ + max B_h 0) ^ 2 * K * ρ ^ t := by
  let M : ℝ := (max B_k 0 * ‖v‖ + max B_h 0) ^ 2
  have hM0 : 0 ≤ M := sq_nonneg _
  have hg_meas : Measurable (fun s ↦ sgdQuadLoss k h s v) := by
    simp_rw [sgdQuadLoss_apply]
    exact ((measurable_inner_const hk_meas v).sub hh_meas).pow_const 2
  have hg_bdd : ∀ s, |sgdQuadLoss k h s v| ≤ M := fun s ↦ by
    rw [abs_of_nonneg (sgdQuadLoss_nonneg k h s v), sgdQuadLoss_apply, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hk_bdd s).trans (le_max_left _ _)) (norm_nonneg _)))
      ((hh_bdd s).trans (le_max_left _ _)))) 2
  have hstep_eq : sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t v =
      ∫ x, ∫ y, sgdQuadLoss k h y v ∂((κ ^ t) x) ∂μ₀ := by
    rw [sgdStepLoss_def]
    have hmap := integral_map (μ := markovChainLaw μ₀ κ) (φ := fun x : ℕ → S ↦ x t)
      (measurable_pi_apply t).aemeasurable hg_meas.aestronglyMeasurable
    rw [← hmap, Measure.markovChainLaw_map_eval]
    exact Measure.integral_bind (κ ^ t).aemeasurable (integrable_of_bounded hg_meas hg_bdd)
  have hintOp : Integrable (fun x ↦ ∫ y, sgdQuadLoss k h y v ∂((κ ^ t) x)) μ₀ := by
    rw [← Kernel.integralOp_def]
    exact integrable_of_bounded (M := M) ((κ ^ t).measurable_integralOp hg_meas) fun x ↦ by
      rw [Kernel.integralOp_apply]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono (integrable_of_bounded hg_meas hg_bdd).abs (integrable_const M)
          hg_bdd).trans_eq (by simp [probReal_univ]))
  have hdiff_meas : Measurable (fun x ↦ (∫ y, sgdQuadLoss k h y v ∂((κ ^ t) x)) -
      ∫ s, sgdQuadLoss k h s v ∂π) := by
    have heq : (fun x ↦ (∫ y, sgdQuadLoss k h y v ∂((κ ^ t) x)) -
        ∫ s, sgdQuadLoss k h s v ∂π) =
        fun x ↦ (κ ^ t).integralOp (fun y ↦ sgdQuadLoss k h y v) x -
          ∫ s, sgdQuadLoss k h s v ∂π := by
      ext x; rw [Kernel.integralOp_apply]
    rw [heq]
    exact ((κ ^ t).measurable_integralOp hg_meas).sub measurable_const
  have hdiff_bdd : ∀ x, |(∫ y, sgdQuadLoss k h y v ∂((κ ^ t) x)) -
      ∫ s, sgdQuadLoss k h s v ∂π| ≤ M * K * ρ ^ t := fun x ↦ by
    rw [mul_assoc]
    exact (abs_integral_sub_integral_le_mul_tvDist hg_meas hg_bdd).trans
      (mul_le_mul_of_nonneg_left (herg t x) hM0)
  rw [hstep_eq, sgdPopLoss_def]
  have hdiff : (∫ x, ∫ y, sgdQuadLoss k h y v ∂((κ ^ t) x) ∂μ₀) -
      ∫ s, sgdQuadLoss k h s v ∂π =
      ∫ x, ((∫ y, sgdQuadLoss k h y v ∂((κ ^ t) x)) - ∫ s, sgdQuadLoss k h s v ∂π) ∂μ₀ := by
    rw [integral_sub hintOp (integrable_const _)]
    simp [probReal_univ]
  rw [hdiff]
  calc _ ≤ ∫ x, |(∫ y, sgdQuadLoss k h y v ∂((κ ^ t) x)) - ∫ s, sgdQuadLoss k h s v ∂π| ∂μ₀ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : S, M * K * ρ ^ t ∂μ₀ :=
        integral_mono (integrable_of_bounded hdiff_meas hdiff_bdd).abs (integrable_const _)
          hdiff_bdd
    _ = M * K * ρ ^ t := by simp [probReal_univ]

end CanonicalSGDHelpers

section QuantitativeSGDBounds

variable {S : Type*} {d : ℕ}

/-- Deterministic time-wise uniform norm bound on the canonical-path SGD iterates `v_t(x)`. -/
theorem exists_norm_bound_sgdIter {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ}
    {B_k B_h : ℝ} (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    (α : ℕ → ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ t, ∃ R ≥ 0, ∀ x : ℕ → S, ‖sgdIter k h α (fun n x ↦ x n) v₀ t x‖ ≤ R := by
  let Bk := max B_k 0; let Bh := max B_h 0
  intro t
  induction t with
  | zero => exact ⟨‖v₀‖, norm_nonneg _, fun _ ↦ by rw [sgdIter_zero]⟩
  | succ t ih =>
    obtain ⟨R, hR0, hR⟩ := ih
    refine ⟨R + |α t| * (2 * (Bk * R + Bh) * Bk), by positivity, fun x ↦ ?_⟩
    rw [sgdIter_succ]
    set wt := sgdIter k h α (fun n x ↦ x n) v₀ t x
    set gt := (2 * (⟪k (x t), wt⟫_ℝ - h (x t))) • k (x t)
    have hg : ‖gt‖ ≤ 2 * (Bk * R + Bh) * Bk := by
      rw [show gt = (2 * (⟪k (x t), wt⟫_ℝ - h (x t))) • k (x t) from rfl,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
      have hk1 : ‖k (x t)‖ ≤ Bk := (hk_bdd _).trans (le_max_left _ _)
      have h1 : |⟪k (x t), wt⟫_ℝ - h (x t)| ≤ Bk * R + Bh :=
        (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul hk1 (hR x) (norm_nonneg _) (le_max_right _ _)))
          ((hh_bdd _).trans (le_max_left _ _)))
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) hk1 (norm_nonneg _)
        (by positivity)
    calc ‖wt - α t • gt‖ ≤ ‖wt‖ + |α t| * ‖gt‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le wt (α t • gt)
      _ ≤ R + |α t| * (2 * (Bk * R + Bh) * Bk) :=
          add_le_add (hR x) (mul_le_mul_of_nonneg_left hg (abs_nonneg _))

/-- Helper bounding a quadratic-plus-linear Poisson functional `PΨ` and its Lipschitz
difference in `w`. -/
theorem poissonQuad_bounds {uP : Fin d → Fin d → S → ℝ} {wP : Fin d → S → ℝ}
    {Mu Mw : ℝ} (hMu : 0 ≤ Mu) (hMw : 0 ≤ Mw)
    (hu : ∀ i j s, |uP i j s| ≤ Mu) (hw : ∀ i s, |wP i s| ≤ Mw)
    (vStar : EuclideanSpace ℝ (Fin d)) :
    let PΨ : S → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦
      2 * (∑ i : Fin d, ∑ j : Fin d, (w i - vStar i) * (w j - vStar j) * uP i j s) +
        ∑ i : Fin d, (w i - vStar i) * wP i s
    let CΨ : ℝ := 2 * (d : ℝ) ^ 2 * Mu + (d : ℝ) * Mw
    (∀ s w, |PΨ s w| ≤ CΨ * (‖w - vStar‖ ^ 2 + 1)) ∧
      (∀ s w₁ w₂,
        |PΨ s w₁ - PΨ s w₂| ≤ CΨ * ‖w₁ - w₂‖ * (‖w₁ - vStar‖ + ‖w₂ - vStar‖ + 1)) := by
  intro PΨ CΨ
  have hc (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) : |w i - vStar i| ≤ ‖w - vStar‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w - vStar) i
  refine ⟨fun s w ↦ ?_, fun s w₁ w₂ ↦ ?_⟩
  · have h1 : |∑ i : Fin d, ∑ j : Fin d, (w i - vStar i) * (w j - vStar j) * uP i j s| ≤
        (d : ℝ) ^ 2 * Mu * ‖w - vStar‖ ^ 2 := by
      calc |∑ i : Fin d, ∑ j : Fin d, (w i - vStar i) * (w j - vStar j) * uP i j s|
          ≤ ∑ i : Fin d, ∑ j : Fin d, |(w i - vStar i) * (w j - vStar j) * uP i j s| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖w - vStar‖ ^ 2 * Mu :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul, sq]
              exact mul_le_mul (mul_le_mul (hc w i) (hc w j) (abs_nonneg _) (norm_nonneg _))
                (hu i j s) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (d : ℝ) ^ 2 * Mu * ‖w - vStar‖ ^ 2 := by simp [sq]; ring
    have h2 : |∑ i : Fin d, (w i - vStar i) * wP i s| ≤ (d : ℝ) * Mw * ‖w - vStar‖ := by
      calc |∑ i : Fin d, (w i - vStar i) * wP i s|
          ≤ ∑ i : Fin d, |(w i - vStar i) * wP i s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, ‖w - vStar‖ * Mw := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hc w i) (hw i s) (abs_nonneg _) (norm_nonneg _)
        _ = (d : ℝ) * Mw * ‖w - vStar‖ := by simp; ring
    have htr : |PΨ s w| ≤
        2 * |∑ i : Fin d, ∑ j : Fin d, (w i - vStar i) * (w j - vStar j) * uP i j s| +
          |∑ i : Fin d, (w i - vStar i) * wP i s| := by
      dsimp only [PΨ]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg zero_le_two])
    have hlin : ‖w - vStar‖ ≤ ‖w - vStar‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖w - vStar‖ - 1)]
    dsimp only [CΨ]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hMw]
  · have hc12 (i : Fin d) : |w₁ i - w₂ i| ≤ ‖w₁ - w₂‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (w₁ - w₂) i
    let diffTerm (i j : Fin d) : ℝ :=
      (w₁ i - vStar i) * (w₁ j - vStar j) - (w₂ i - vStar i) * (w₂ j - vStar j)
    have hdiff : PΨ s w₁ - PΨ s w₂ =
        2 * (∑ i : Fin d, ∑ j : Fin d, diffTerm i j * uP i j s) +
          ∑ i : Fin d, (w₁ i - w₂ i) * wP i s := by
      dsimp only [PΨ, diffTerm]
      have ha : (∑ i : Fin d, ∑ j : Fin d, (w₁ i - vStar i) * (w₁ j - vStar j) * uP i j s) -
          (∑ i : Fin d, ∑ j : Fin d, (w₂ i - vStar i) * (w₂ j - vStar j) * uP i j s) =
          ∑ i : Fin d, ∑ j : Fin d, ((w₁ i - vStar i) * (w₁ j - vStar j) -
            (w₂ i - vStar i) * (w₂ j - vStar j)) * uP i j s := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hb : (∑ i : Fin d, (w₁ i - vStar i) * wP i s) -
          (∑ i : Fin d, (w₂ i - vStar i) * wP i s) = ∑ i : Fin d, (w₁ i - w₂ i) * wP i s := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have h1 : |∑ i : Fin d, ∑ j : Fin d, diffTerm i j * uP i j s| ≤
        (d : ℝ) ^ 2 * Mu * ‖w₁ - w₂‖ * (‖w₁ - vStar‖ + ‖w₂ - vStar‖) := by
      calc |∑ i : Fin d, ∑ j : Fin d, diffTerm i j * uP i j s|
          ≤ ∑ i : Fin d, ∑ j : Fin d, |diffTerm i j * uP i j s| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖w₁ - w₂‖ * (‖w₁ - vStar‖ + ‖w₂ - vStar‖) * Mu := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]
            have hf : |diffTerm i j| ≤ ‖w₁ - w₂‖ * (‖w₁ - vStar‖ + ‖w₂ - vStar‖) := by
              rw [show diffTerm i j =
                  (w₁ i - w₂ i) * (w₁ j - vStar j) + (w₂ i - vStar i) * (w₁ j - w₂ j) by
                    dsimp only [diffTerm]; ring]
              calc _ ≤ |w₁ i - w₂ i| * |w₁ j - vStar j| +
                    |w₂ i - vStar i| * |w₁ j - w₂ j| := by
                    simpa only [abs_mul] using abs_add_le
                      ((w₁ i - w₂ i) * (w₁ j - vStar j)) ((w₂ i - vStar i) * (w₁ j - w₂ j))
                _ ≤ ‖w₁ - w₂‖ * ‖w₁ - vStar‖ + ‖w₂ - vStar‖ * ‖w₁ - w₂‖ :=
                    add_le_add (mul_le_mul (hc12 i) (hc w₁ j) (abs_nonneg _) (norm_nonneg _))
                      (mul_le_mul (hc w₂ i) (hc12 j) (abs_nonneg _) (norm_nonneg _))
                _ = _ := by ring
            exact mul_le_mul hf (hu i j s) (abs_nonneg _) (by positivity)
        _ = (d : ℝ) ^ 2 * Mu * ‖w₁ - w₂‖ * (‖w₁ - vStar‖ + ‖w₂ - vStar‖) := by
            simp [sq]; ring
    have h2 : |∑ i : Fin d, (w₁ i - w₂ i) * wP i s| ≤ (d : ℝ) * Mw * ‖w₁ - w₂‖ := by
      calc |∑ i : Fin d, (w₁ i - w₂ i) * wP i s|
          ≤ ∑ i : Fin d, |(w₁ i - w₂ i) * wP i s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin d, ‖w₁ - w₂‖ * Mw := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hc12 i) (hw i s) (abs_nonneg _) (norm_nonneg _)
        _ = (d : ℝ) * Mw * ‖w₁ - w₂‖ := by simp; ring
    rw [hdiff]
    have htr : |2 * (∑ i : Fin d, ∑ j : Fin d, diffTerm i j * uP i j s) +
        ∑ i : Fin d, (w₁ i - w₂ i) * wP i s| ≤
        2 * |∑ i : Fin d, ∑ j : Fin d, diffTerm i j * uP i j s| +
          |∑ i : Fin d, (w₁ i - w₂ i) * wP i s| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg zero_le_two])
    dsimp only [CΨ]
    have hnn1 : 0 ≤ (d : ℝ) ^ 2 * Mu * ‖w₁ - w₂‖ := by positivity
    have hnn2 : 0 ≤ (d : ℝ) * Mw * ‖w₁ - w₂‖ := by positivity
    nlinarith [norm_nonneg (w₁ - vStar), norm_nonneg (w₂ - vStar)]

end QuantitativeSGDBounds

section CounterexampleRandomAlphaProp21

/-- Symmetric `±1` target `h_rad false = -1`, `h_rad true = 1`. -/
def h_rad (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional unfolding of `h_rad`. -/
theorem h_rad_def (b : Bool) : h_rad b = if b then 1 else -1 := by rfl

/-- Symmetric two-state Markov kernel on `Bool` staying at `b` with probability `3 / 4` and
flipping to `!b` with probability `1 / 4`, realized as
`resetMixtureKernel (1 / 2) uniformBoolMeasure`. -/
def κ_bias : Kernel Bool Bool := resetMixtureKernel (1 / 2) uniformBoolMeasure

/-- Definitional unfolding of `κ_bias`. -/
theorem κ_bias_def : κ_bias = resetMixtureKernel (1 / 2) uniformBoolMeasure := by rfl

/-- `κ_bias` is a Markov kernel. -/
instance isMarkovKernel_κ_bias : IsMarkovKernel κ_bias := by
  rw [κ_bias_def]
  exact isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) uniformBoolMeasure

/-- `uniformBoolMeasure` is invariant under `κ_bias`. -/
theorem invariant_κ_bias : κ_bias.Invariant uniformBoolMeasure := by
  rw [κ_bias_def]
  exact invariant_resetMixtureKernel (by norm_num) (by norm_num) uniformBoolMeasure

/-- `κ_bias` satisfies global Doeblin minorization with constant `1 / 2` and
`uniformBoolMeasure`. -/
theorem isDoeblinMinorized_κ_bias : IsDoeblinMinorized κ_bias (1 / 2) uniformBoolMeasure := by
  rw [κ_bias_def]
  exact isDoeblinMinorized_resetMixtureKernel (by norm_num) uniformBoolMeasure

/-- Uniform geometric ergodicity of `κ_bias` toward `uniformBoolMeasure` with rate `1 / 2`. -/
theorem tvDist_pow_κ_bias_le (t : ℕ) (s : Bool) :
    tvDist ((κ_bias ^ t) s) uniformBoolMeasure ≤ 2 * (1 / 2 : ℝ) ^ t := by
  have hcomp := isDoeblinMinorized_κ_bias.tvDist_pow_comp_le
    (μ := Measure.dirac s) (μ' := uniformBoolMeasure) t
  rw [Measure.dirac_bind (κ_bias ^ t).measurable, invariant_κ_bias.pow_comp t] at hcomp
  simpa only [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] using hcomp

private lemma uniformBoolMeasure_singleton (b : Bool) :
    uniformBoolMeasure {b} = (1 / 2 : ℝ≥0∞) := by
  rw [uniformBoolMeasure_def]
  cases b <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

private lemma κ_bias_apply_singleton (b c : Bool) :
    κ_bias b {c} = if b = c then (3 / 4 : ℝ≥0∞) else 1 / 4 := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [κ_bias_def, resetMixtureKernel_apply', uniformBoolMeasure_singleton, h12, h34, h14]
  cases b <;> cases c <;>
    simp only [Measure.dirac_apply' _ (measurableSet_singleton _), Set.mem_singleton_iff,
      Set.indicator_of_mem, Set.indicator_of_notMem, Pi.one_apply, reduceCtorEq,
      not_false_eq_true, mul_one, mul_zero, zero_add, ite_true, ite_false] <;>
    · rw [← ENNReal.ofReal_mul (by norm_num)]
      try rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1; norm_num

private lemma κ_bias_apply_self (b : Bool) : κ_bias b {b} = 3 / 4 := by
  simp [κ_bias_apply_singleton]

private lemma κ_bias_apply_not (b : Bool) : κ_bias b {!b} = 1 / 4 := by
  cases b <;> simp [κ_bias_apply_singleton]

/-- Strictly `ℱ_{t-1}`-predictable random step-size sequence `α_rand 0 _ = 0` and
`α_rand (t + 1) ω = if ω t then 1 / (8 * (t + 2)) else 0`. -/
def α_rand (t : ℕ) (ω : ℕ → Bool) : ℝ :=
  match t with
  | 0 => 0
  | n + 1 => if ω n then 1 / (8 * ((n : ℝ) + 2)) else 0

/-- Definitional unfolding of `α_rand`. -/
theorem α_rand_def (t : ℕ) (ω : ℕ → Bool) :
    α_rand t ω = match t with
      | 0 => 0
      | n + 1 => if ω n then 1 / (8 * ((n : ℝ) + 2)) else 0 := by cases t <;> rfl

/-- Initial value of `α_rand` at `t = 0`. -/
@[simp] theorem α_rand_zero (ω : ℕ → Bool) : α_rand 0 ω = 0 := by rfl

/-- Predictable step size `α_rand (n + 1)` depends only on `ω n`. -/
@[simp] theorem α_rand_succ (n : ℕ) (ω : ℕ → Bool) :
    α_rand (n + 1) ω = if ω n then 1 / (8 * ((n : ℝ) + 2)) else 0 := by rfl

/-- Stochastic gradient descent iterate driven by the predictable random step sizes `α_rand`,
canonical feature `ceK`, and target `h_rad`. -/
def v_rand : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 1)
  | 0, _ => 0
  | t + 1, ω =>
    let v := v_rand t ω
    v - α_rand t ω • ((2 * (⟪ceK (ω t), v⟫_ℝ - h_rad (ω t))) • ceK (ω t))

/-- Definitional characterization of `v_rand`. -/
theorem v_rand_def (t : ℕ) (ω : ℕ → Bool) :
    v_rand t ω = match t with
      | 0 => 0
      | m + 1 =>
        let v := v_rand m ω
        v - α_rand m ω • ((2 * (⟪ceK (ω m), v⟫_ℝ - h_rad (ω m))) • ceK (ω m)) := by cases t <;> rfl

/-- Initial value of `v_rand` at `t = 0`. -/
@[simp] theorem v_rand_zero (ω : ℕ → Bool) : v_rand 0 ω = 0 := by rfl

/-- One-step recursion for `v_rand`. -/
@[simp] theorem v_rand_succ (t : ℕ) (ω : ℕ → Bool) :
    v_rand (t + 1) ω =
      v_rand t ω - α_rand t ω • ((2 * (⟪ceK (ω t), v_rand t ω⟫_ℝ - h_rad (ω t))) • ceK (ω t)) := by
  rfl

private def radWeight (n : ℕ) : ℝ := 1 / (8 * ((n : ℝ) + 2))

private def radDelta (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

private lemma radWeight_pos (n : ℕ) : 0 < radWeight n := by dsimp only [radWeight]; positivity

private lemma radWeight_le (n : ℕ) : radWeight n ≤ 1 / 16 := by
  dsimp only [radWeight]
  have hn : (16 : ℝ) ≤ 8 * ((n : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [one_div]; exact (inv_anti₀ (by norm_num) hn).trans_eq (by norm_num)

private lemma radWeight_anti : Antitone radWeight := fun m n hmn ↦ by
  dsimp only [radWeight]
  have hm : (0 : ℝ) < 8 * ((m : ℝ) + 2) := by positivity
  gcongr

private lemma radWeight_not_summable : ¬ Summable radWeight := fun hsum ↦ by
  have h1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) := by
    rw [show (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) = fun n : ℕ ↦ 8 * radWeight n from
      funext fun n ↦ by dsimp only [radWeight]; field_simp]
    exact hsum.mul_left 8
  exact isRobbinsMonroStepSize_one_div_succ.not_summable ((summable_nat_add_iff 1).mp <| by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h1)

private lemma radWeight_sq_summable : Summable (fun n : ℕ ↦ radWeight n ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      (summable_nat_add_iff 1).mpr isRobbinsMonroStepSize_one_div_succ.summable_sq
  rw [show (fun n : ℕ ↦ radWeight n ^ 2) =
      fun n : ℕ ↦ (1 / 64 : ℝ) * (1 / ((n : ℝ) + 2)) ^ 2 from
    funext fun n ↦ by dsimp only [radWeight]; field_simp; ring]
  exact h1.mul_left (1 / 64)

private lemma α_rand_nonneg (t : ℕ) (ω : ℕ → Bool) : 0 ≤ α_rand t ω := by
  cases t with | zero => simp | succ n => rw [α_rand_succ]; split_ifs <;> positivity

private lemma α_rand_le (t : ℕ) (ω : ℕ → Bool) : α_rand t ω ≤ 1 / 16 := by
  cases t with
  | zero => simp
  | succ n =>
    rw [α_rand_succ]
    split_ifs
    · exact radWeight_le n
    · norm_num

private lemma α_rand_succ_le_radWeight (n : ℕ) (ω : ℕ → Bool) :
    α_rand (n + 1) ω ≤ radWeight n := by
  rw [α_rand_succ]
  split_ifs
  · exact le_rfl
  · exact (radWeight_pos n).le

private lemma measurable_α_rand_succ (n : ℕ) : Measurable[Filtration.piLE n] (α_rand (n + 1)) := by
  rw [show α_rand (n + 1) = fun ω ↦ (fun b : Bool ↦ if b then radWeight n else 0) (ω n) from
    funext fun ω ↦ by simp [α_rand_succ, radWeight]]
  exact (measurable_of_countable (f := fun b : Bool ↦ if b then radWeight n else 0)).comp
    (Filtration.adapted_piLE n)

private lemma measurable_v_rand_succ (n : ℕ) : Measurable[Filtration.piLE n] (v_rand (n + 1)) := by
  induction n with
  | zero =>
    rw [show v_rand 1 = fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1)) from funext fun ω ↦ by ext i; simp]
    exact measurable_const
  | succ m ih =>
    rw [show v_rand (m + 2) = fun ω ↦ v_rand (m + 1) ω - α_rand (m + 1) ω •
        ((2 * (⟪ceK (ω (m + 1)), v_rand (m + 1) ω⟫_ℝ - h_rad (ω (m + 1)))) •
          ceK (ω (m + 1))) from funext fun ω ↦ v_rand_succ (m + 1) ω]
    have hv := ih.mono (Filtration.piLE.mono m.le_succ) le_rfl
    have hα := (measurable_α_rand_succ m).mono (Filtration.piLE.mono m.le_succ) le_rfl
    have hω : Measurable[Filtration.piLE (m + 1)] (fun ω : ℕ → Bool ↦ ω (m + 1)) :=
      Filtration.adapted_piLE (m + 1)
    have hk := (measurable_of_countable (f := ceK)).comp hω
    have hh := (measurable_of_countable (f := h_rad)).comp hω
    exact hv.sub (hα.smul
      ((((((continuous_inner (𝕜 := ℝ)).measurable.comp (hk.prodMk hv)).sub hh).const_mul 2)).smul
        hk))

private lemma v_rand_coord_succ (t : ℕ) (ω : ℕ → Bool) :
    (v_rand (t + 1) ω) 0 =
      (1 - 2 * α_rand t ω) * (v_rand t ω) 0 + 2 * α_rand t ω * h_rad (ω t) := by
  rw [v_rand_succ]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ceK_inner]
  rw [show ceK (ω t) 0 = 1 from rfl, mul_one]; ring

private lemma abs_h_rad (b : Bool) : |h_rad b| = 1 := by cases b <;> norm_num [h_rad_def]

private lemma abs_sq_le_sq {x M : ℝ} (h : |x| ≤ M) : |x ^ 2| ≤ M ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma abs_v_rand_coord_le_one (t : ℕ) (ω : ℕ → Bool) : |(v_rand t ω) 0| ≤ 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [v_rand_coord_succ]
    have hα0 := α_rand_nonneg t ω
    have h1a : 0 ≤ 1 - 2 * α_rand t ω := by linarith [α_rand_le t ω]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1a, abs_of_nonneg (mul_nonneg zero_le_two hα0), abs_h_rad]
    nlinarith [ih]

private lemma κ_bias_integralOp (φ : Bool → ℝ) (b : Bool) :
    κ_bias.integralOp φ b = (3 / 4 : ℝ) * φ b + (1 / 4 : ℝ) * φ (!b) := by
  rw [Kernel.integralOp_apply, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have h34 : (κ_bias b).real {b} = 3 / 4 := by
    simp [Measure.real, κ_bias_apply_self, ENNReal.toReal_div]
  have h14 : (κ_bias b).real {!b} = 1 / 4 := by simp [Measure.real, κ_bias_apply_not]
  cases b <;> simp only [Bool.not_true, Bool.not_false, smul_eq_mul] at h34 h14 ⊢
  · rw [h14, h34]; ring
  · rw [h34, h14]

private lemma κ_bias_integralOp_radDelta (b : Bool) :
    κ_bias.integralOp radDelta b = (1 / 2 : ℝ) * radDelta b := by
  rw [κ_bias_integralOp]; cases b <;> simp [radDelta] <;> norm_num

private lemma κ_bias_integralOp_h_rad (b : Bool) : κ_bias.integralOp h_rad b = radDelta b := by
  rw [κ_bias_integralOp]; cases b <;> simp [h_rad_def, radDelta] <;> norm_num

private lemma bdd_add {α : Type*} {f g : α → ℝ}
    (hf : ∃ M₁, ∀ x, |f x| ≤ M₁) (hg : ∃ M₂, ∀ x, |g x| ≤ M₂) : ∃ M, ∀ x, |f x + g x| ≤ M := by
  obtain ⟨M₁, h₁⟩ := hf; obtain ⟨M₂, h₂⟩ := hg
  exact ⟨M₁ + M₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

private lemma bdd_sub {α : Type*} {f g : α → ℝ}
    (hf : ∃ M₁, ∀ x, |f x| ≤ M₁) (hg : ∃ M₂, ∀ x, |g x| ≤ M₂) : ∃ M, ∀ x, |f x - g x| ≤ M := by
  obtain ⟨M₁, h₁⟩ := hf; obtain ⟨M₂, h₂⟩ := hg
  exact ⟨M₁ + M₂, fun x ↦ (abs_sub _ _).trans (add_le_add (h₁ x) (h₂ x))⟩

private lemma bdd_mul {α : Type*} {f g : α → ℝ}
    (hf : ∃ M₁, ∀ x, |f x| ≤ M₁) (hg : ∃ M₂, ∀ x, |g x| ≤ M₂) : ∃ M, ∀ x, |f x * g x| ≤ M := by
  obtain ⟨M₁, h₁⟩ := hf; obtain ⟨M₂, h₂⟩ := hg
  refine ⟨max M₁ 0 * max M₂ 0, fun x ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((h₁ x).trans (le_max_left _ _)) ((h₂ x).trans (le_max_left _ _))
    (abs_nonneg _) (le_max_right _ _)

private lemma integrable_piLE_of_abs_le {S : Type*} [MeasurableSpace S]
    {P : Measure (ℕ → S)} [IsFiniteMeasure P] {n : ℕ} {f : (ℕ → S) → ℝ} {M : ℝ}
    (hf : StronglyMeasurable[Filtration.piLE n] f) (hb : ∀ ω, |f ω| ≤ M) : Integrable f P :=
  Integrable.of_bound (hf.mono (Filtration.piLE.le n)).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hb ω)

private lemma condExp_piLE_le_integralOp {S : Type*} [MeasurableSpace S]
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) {F G A : (ℕ → S) → ℝ} {ψ : S → ℝ} {Mψ : ℝ}
    (hF_m : Measurable F) (hF_bdd : ∃ MF, ∀ ω, |F ω| ≤ MF)
    (hG_sm : StronglyMeasurable[Filtration.piLE n] G) (hG_bdd : ∃ MG, ∀ ω, |G ω| ≤ MG)
    (hA_sm : StronglyMeasurable[Filtration.piLE n] A) (hA_bdd : ∃ MA, ∀ ω, |A ω| ≤ MA)
    (hψ_m : Measurable ψ) (hψ_bdd : ∀ s, |ψ s| ≤ Mψ)
    (hle : ∀ ω, F ω ≤ G ω + A ω * ψ (ω (n + 1))) :
    (markovChainLaw μ₀ κ)[F | Filtration.piLE n] ≤ᵐ[markovChainLaw μ₀ κ]
      fun ω ↦ G ω + A ω * κ.integralOp ψ (ω n) := by
  let P := markovChainLaw μ₀ κ
  obtain ⟨MF, hF_b⟩ := hF_bdd; obtain ⟨MG, hG_b⟩ := hG_bdd; obtain ⟨MA, hA_b⟩ := hA_bdd
  have hF_int : Integrable F P := Integrable.of_bound hF_m.aestronglyMeasurable MF
    (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hF_b ω)
  have hG_int := integrable_piLE_of_abs_le (P := P) hG_sm hG_b
  have hψ_int : Integrable (fun ω : ℕ → S ↦ ψ (ω (n + 1))) P :=
    Integrable.of_bound (hψ_m.comp (measurable_pi_apply _)).aestronglyMeasurable Mψ
      (Filter.Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hψ_bdd _)
  have hAψ_int : Integrable (fun ω : ℕ → S ↦ A ω * ψ (ω (n + 1))) P :=
    Integrable.of_bound ((hA_sm.mono (Filtration.piLE.le n)).mul
        (hψ_m.comp (measurable_pi_apply _)).stronglyMeasurable).aestronglyMeasurable
      (max MA 0 * max Mψ 0) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hA_b ω).trans (le_max_left _ _))
          ((hψ_bdd _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
  have hmono : P[F | Filtration.piLE n] ≤ᵐ[P] P[G + fun ω ↦ A ω * ψ (ω (n + 1)) |
      Filtration.piLE n] :=
    condExp_mono hF_int (hG_int.add hAψ_int) (Filter.Eventually.of_forall hle)
  have hadd := condExp_add hG_int hAψ_int (Filtration.piLE n) (μ := P)
  have hpull := condExp_mul_of_stronglyMeasurable_left hA_sm hAψ_int hψ_int
  have hce := condExp_eval_succ_markovChainLaw (μ₀ := μ₀) κ hψ_m hψ_bdd n
  filter_upwards [hmono, hadd, hpull, hce] with ω h1 h2 h3 h4
  simp only [Pi.add_apply] at h2; simp only [Pi.mul_apply] at h3
  change P[fun ω' ↦ A ω' * ψ (ω' (n + 1)) | Filtration.piLE n] ω =
    A ω * P[fun ω' ↦ ψ (ω' (n + 1)) | Filtration.piLE n] ω at h3
  rw [h2, condExp_of_stronglyMeasurable (Filtration.piLE.le n) hG_sm hG_int, h3, h4] at h1
  exact h1

private def biasMartingale (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ t ∈ Finset.range n, radWeight t * (radDelta (ω (t + 1)) - (1 / 2) * radDelta (ω t))

private lemma biasMartingale_succ (n : ℕ) (ω : ℕ → Bool) :
    biasMartingale (n + 1) ω =
      biasMartingale n ω + radWeight n * (radDelta (ω (n + 1)) - (1 / 2) * radDelta (ω n)) :=
  Finset.sum_range_succ _ n

private lemma abs_radDelta (b : Bool) : |radDelta b| = 1 / 2 := by cases b <;> norm_num [radDelta]

private lemma abs_radDelta_step_le (b₁ b₂ : Bool) : |radDelta b₁ - (1 / 2) * radDelta b₂| ≤ 1 :=
  (abs_sub _ _).trans (by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_radDelta, abs_radDelta]
    norm_num)

private lemma measurable_biasMartingale (n : ℕ) :
    Measurable[Filtration.piLE n] (biasMartingale n) := by
  refine Finset.measurable_sum _ fun t ht ↦ ?_
  have ht_lt : t < n := Finset.mem_range.mp ht
  have h1 : Measurable[Filtration.piLE n] (fun ω : ℕ → Bool ↦ radDelta (ω (t + 1))) :=
    (measurable_of_countable (f := radDelta)).comp
      ((Filtration.adapted_piLE (t + 1)).mono (Filtration.piLE.mono ht_lt) le_rfl)
  have h0 : Measurable[Filtration.piLE n] (fun ω : ℕ → Bool ↦ radDelta (ω t)) :=
    (measurable_of_countable (f := radDelta)).comp
      ((Filtration.adapted_piLE t).mono (Filtration.piLE.mono ht_lt.le) le_rfl)
  exact (h1.sub (h0.const_mul (1 / 2))).const_mul (radWeight t)

private lemma abs_biasMartingale_le (n : ℕ) (ω : ℕ → Bool) : |biasMartingale n ω| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ))
      fun t _ ↦ ?_).trans_eq (by simp))
  rw [abs_mul, abs_of_pos (radWeight_pos t)]
  exact (mul_le_mul (radWeight_le t) (abs_radDelta_step_le _ _) (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

private lemma abs_sum_radWeight_sub_succ_le (d : ℕ → ℝ) (hd : ∀ t, |d t| ≤ 1 / 2) (n : ℕ) :
    |∑ t ∈ Finset.range n, radWeight t * (d t - d (t + 1))| ≤ 1 / 8 := by
  cases n with
  | zero => simp
  | succ m =>
    have hpart : ∀ k : ℕ, ∑ t ∈ Finset.range (k + 1), radWeight t * (d t - d (t + 1)) =
        radWeight 0 * d 0 - radWeight k * d (k + 1) -
          ∑ t ∈ Finset.range k, (radWeight t - radWeight (t + 1)) * d (t + 1) := fun k ↦ by
      induction k with
      | zero => simp; ring
      | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    rw [hpart m]
    have hterm (k j : ℕ) : |radWeight k * d j| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos (radWeight_pos k)]; nlinarith [radWeight_le k, hd j, radWeight_pos k]
    have hsum : |∑ t ∈ Finset.range m, (radWeight t - radWeight (t + 1)) * d (t + 1)| ≤ 1 / 32 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        (g := fun t ↦ (radWeight t - radWeight (t + 1)) * (1 / 2)) fun t _ ↦ ?_).trans ?_)
      · have hnn := sub_nonneg.mpr (radWeight_anti (Nat.le_succ t))
        rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_left (hd (t + 1)) hnn
      · rw [← Finset.sum_mul, Finset.sum_range_sub' radWeight m]
        nlinarith [radWeight_le 0, radWeight_pos m]
    have htri := (abs_sub (radWeight 0 * d 0 - radWeight m * d (m + 1))
      (∑ t ∈ Finset.range m, (radWeight t - radWeight (t + 1)) * d (t + 1))).trans
      (add_le_add (abs_sub _ _) le_rfl)
    linarith [htri, hterm 0 0, hterm m (m + 1), hsum]

private lemma ae_not_summable_α_rand :
    ∀ᵐ ω ∂(markovChainLaw uniformBoolMeasure κ_bias), ¬ Summable (fun t ↦ α_rand t ω) := by
  let P := markovChainLaw uniformBoolMeasure κ_bias
  let V : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ biasMartingale n ω ^ 2
  let ξ : ℕ → (ℕ → Bool) → ℝ := fun n _ ↦ radWeight n ^ 2
  have hVm (n) : Measurable[Filtration.piLE n] (V n) := (measurable_biasMartingale n).pow_const 2
  have hV_bdd (n ω) : |V n ω| ≤ (n : ℝ) ^ 2 := abs_sq_le_sq (abs_biasMartingale_le n ω)
  have hASM : IsAlmostSupermartingale V 0 0 ξ Filtration.piLE P := by
    refine isAlmostSupermartingale_iff.mpr ⟨fun n ↦ (hVm n).stronglyMeasurable,
      stronglyAdapted_zero ℝ Filtration.piLE, stronglyAdapted_zero ℝ Filtration.piLE,
      fun _ ↦ stronglyMeasurable_const,
      fun n ↦ integrable_piLE_of_abs_le (hVm n).stronglyMeasurable (hV_bdd n),
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ sq_nonneg _,
      fun _ ↦ EventuallyLE.rfl, fun _ ↦ EventuallyLE.rfl,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ sq_nonneg _, fun n ↦ ?_⟩
    let G : (ℕ → Bool) → ℝ := fun ω ↦
      biasMartingale n ω ^ 2 - radWeight n * biasMartingale n ω * radDelta (ω n) + radWeight n ^ 2
    let A : (ℕ → Bool) → ℝ := fun ω ↦ 2 * radWeight n * biasMartingale n ω
    have hGm : StronglyMeasurable[Filtration.piLE n] G :=
      ((((measurable_biasMartingale n).pow_const 2).sub
        (((measurable_biasMartingale n).const_mul (radWeight n)).mul
          ((measurable_of_countable (f := radDelta)).comp (Filtration.adapted_piLE n)))).add_const
        _).stronglyMeasurable
    have hAm : StronglyMeasurable[Filtration.piLE n] A :=
      ((measurable_biasMartingale n).const_mul (2 * radWeight n)).stronglyMeasurable
    have hle : ∀ ω, V (n + 1) ω ≤ G ω + A ω * radDelta (ω (n + 1)) := fun ω ↦ by
      have hsq_step : (radDelta (ω (n + 1)) - (1 / 2) * radDelta (ω n)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_radDelta_step_le _ _) 2).trans_eq (by norm_num)
      have hexp : V (n + 1) ω = biasMartingale n ω ^ 2 -
          radWeight n * biasMartingale n ω * radDelta (ω n) +
          radWeight n ^ 2 * (radDelta (ω (n + 1)) - (1 / 2) * radDelta (ω n)) ^ 2 +
          (2 * radWeight n * biasMartingale n ω) * radDelta (ω (n + 1)) := by
        dsimp only [V]; rw [biasMartingale_succ]; ring
      rw [hexp]; dsimp only [G, A]; nlinarith [sq_nonneg (radWeight n)]
    have hce := condExp_piLE_le_integralOp (μ₀ := uniformBoolMeasure) κ_bias n
      (F := V (n + 1)) (G := G) (A := A) (ψ := radDelta) (Mψ := 1 / 2)
      ((hVm (n + 1)).mono (Filtration.piLE.le (n + 1)) le_rfl) ⟨_, hV_bdd (n + 1)⟩
      hGm (bdd_add (bdd_sub ⟨_, hV_bdd n⟩ (bdd_mul
        (bdd_mul ⟨_, fun _ ↦ le_rfl⟩ ⟨_, abs_biasMartingale_le n⟩)
        ⟨1 / 2, fun ω ↦ (abs_radDelta (ω n)).le⟩)) ⟨_, fun _ ↦ le_rfl⟩)
      hAm (bdd_mul ⟨_, fun _ ↦ le_rfl⟩ ⟨_, abs_biasMartingale_le n⟩)
      (measurable_of_countable (f := radDelta)) (fun b ↦ (abs_radDelta b).le) hle
    filter_upwards [hce] with ω hω
    refine hω.trans_eq ?_
    rw [κ_bias_integralOp_radDelta]; dsimp only [V, ξ, G, A]; simp only [Pi.zero_apply]; ring
  have hconv := (hASM.ae_summable_and_exists_tendsto (Filter.Eventually.of_forall fun _ ↦
    summable_zero) (Filter.Eventually.of_forall fun _ ↦ radWeight_sq_summable)).2
  filter_upwards [hconv] with ω ⟨_, _, hlim⟩ hsum
  obtain ⟨CM, hCM⟩ := hlim.bddAbove_range
  let BM : ℝ := Real.sqrt (max CM 0)
  have hBM (n) : |biasMartingale n ω| ≤ BM := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((hCM (Set.mem_range_self n)).trans (le_max_left _ _))
  have hbound (n) : ∑ t ∈ Finset.range n, radWeight t ≤
      2 * (∑' t, α_rand (t + 1) ω + 2 * BM + 1 / 4) := by
    have hid : ∑ t ∈ Finset.range n, α_rand (t + 1) ω = 2 * biasMartingale n ω +
        2 * ∑ t ∈ Finset.range n, radWeight t * (radDelta (ω t) - radDelta (ω (t + 1))) +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range n, radWeight t := by
      dsimp only [biasMartingale]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [α_rand_succ]
      cases ω t <;> simp only [Bool.false_eq_true, ↓reduceIte, radDelta, radWeight] <;> ring
    have hα_le := ((summable_nat_add_iff 1).mpr hsum).sum_le_tsum (Finset.range n)
      fun t _ ↦ α_rand_nonneg (t + 1) ω
    have hpart_le := abs_sum_radWeight_sub_succ_le (fun t ↦ radDelta (ω t))
      (fun t ↦ (abs_radDelta _).le) n
    linarith only [hid, hα_le, (abs_le.mp (hBM n)).1, (abs_le.mp hpart_le).1]
  exact radWeight_not_summable (summable_of_sum_range_le (fun t ↦ (radWeight_pos t).le) hbound)

private lemma ae_tendsto_v_rand_coord :
    ∀ᵐ ω ∂(markovChainLaw uniformBoolMeasure κ_bias),
      Tendsto (fun t ↦ (v_rand t ω) 0) atTop (𝓝 (1 / 2)) := by
  let P := markovChainLaw uniformBoolMeasure κ_bias
  let V : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ((v_rand (n + 1) ω) 0 - 1 / 2) ^ 2
  let D : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ 2 * α_rand (n + 1) ω * V n ω
  let ξ : ℕ → (ℕ → Bool) → ℝ := fun n _ ↦ 9 * radWeight n ^ 2
  have hVm (n) : Measurable[Filtration.piLE n] (V n) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
      (measurable_v_rand_succ n)).sub_const _).pow_const 2
  have hDm (n) : Measurable[Filtration.piLE n] (D n) :=
    ((measurable_α_rand_succ n).const_mul 2).mul (hVm n)
  have hu_bdd (n ω) : |(v_rand (n + 1) ω) 0 - 1 / 2| ≤ 3 / 2 :=
    (abs_sub _ _).trans (by linarith [abs_v_rand_coord_le_one (n + 1) ω])
  have hV_bdd (n ω) : |V n ω| ≤ 9 / 4 := (abs_sq_le_sq (hu_bdd n ω)).trans_eq (by norm_num)
  have hASM : IsAlmostSupermartingale V 0 D ξ Filtration.piLE P := by
    refine isAlmostSupermartingale_iff.mpr ⟨fun n ↦ (hVm n).stronglyMeasurable,
      stronglyAdapted_zero ℝ Filtration.piLE, fun n ↦ (hDm n).stronglyMeasurable,
      fun _ ↦ stronglyMeasurable_const,
      fun n ↦ integrable_piLE_of_abs_le (hVm n).stronglyMeasurable (hV_bdd n),
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ sq_nonneg _, fun _ ↦ EventuallyLE.rfl,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (mul_nonneg zero_le_two (α_rand_nonneg _ _)) (sq_nonneg _),
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity, fun n ↦ ?_⟩
    let u : (ℕ → Bool) → ℝ := fun ω ↦ (v_rand (n + 1) ω) 0 - 1 / 2
    let a : (ℕ → Bool) → ℝ := fun ω ↦ α_rand (n + 1) ω
    let G : (ℕ → Bool) → ℝ := fun ω ↦
      u ω ^ 2 * (1 - 2 * a ω) - 2 * a ω * (1 - 2 * a ω) * u ω + 9 * radWeight n ^ 2
    let A : (ℕ → Bool) → ℝ := fun ω ↦ 4 * a ω * (1 - 2 * a ω) * u ω
    have hum : Measurable[Filtration.piLE n] u :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
        (measurable_v_rand_succ n)).sub_const _
    have ham : Measurable[Filtration.piLE n] a := measurable_α_rand_succ n
    have hGm : StronglyMeasurable[Filtration.piLE n] G :=
      ((((hum.pow_const 2).mul ((ham.const_mul 2).const_sub 1)).sub
        (((ham.const_mul 2).mul ((ham.const_mul 2).const_sub 1)).mul hum)).add_const
        _).stronglyMeasurable
    have hAm : StronglyMeasurable[Filtration.piLE n] A :=
      (((ham.const_mul 4).mul ((ham.const_mul 2).const_sub 1)).mul hum).stronglyMeasurable
    have ha0 (ω) : 0 ≤ a ω := α_rand_nonneg (n + 1) ω
    have ha16 (ω) : a ω ≤ 1 / 16 := α_rand_le (n + 1) ω
    have h12 (ω) : |1 - 2 * a ω| ≤ 1 := by
      have := ha0 ω; have := ha16 ω; rw [abs_of_nonneg (by linarith)]; linarith
    have hle : ∀ ω, V (n + 1) ω ≤ G ω + A ω * h_rad (ω (n + 1)) := fun ω ↦ by
      have hrec : (v_rand (n + 2) ω) 0 - 1 / 2 =
          (1 - 2 * a ω) * u ω + 2 * a ω * (h_rad (ω (n + 1)) - 1 / 2) := by
        rw [v_rand_coord_succ]; dsimp only [u, a]; ring
      have hsq1 : (1 - 2 * a ω) ^ 2 * u ω ^ 2 ≤ (1 - 2 * a ω) * u ω ^ 2 :=
        mul_le_mul_of_nonneg_right (by have := ha0 ω; have := ha16 ω; nlinarith) (sq_nonneg _)
      have hξ_sq : 4 * a ω ^ 2 * (h_rad (ω (n + 1)) - 1 / 2) ^ 2 ≤ 9 * radWeight n ^ 2 := by
        have hh2 : (h_rad (ω (n + 1)) - 1 / 2) ^ 2 ≤ 9 / 4 := by
          cases ω (n + 1) <;> norm_num [h_rad_def]
        have haw := pow_le_pow_left₀ (ha0 ω) (α_rand_succ_le_radWeight n ω) 2
        exact (mul_le_mul (mul_le_mul_of_nonneg_left haw zero_le_four) hh2 (sq_nonneg _)
          (by positivity)).trans_eq (by ring)
      have hexp : V (n + 1) ω = (1 - 2 * a ω) ^ 2 * u ω ^ 2 +
          4 * a ω * (1 - 2 * a ω) * u ω * (h_rad (ω (n + 1)) - 1 / 2) +
          4 * a ω ^ 2 * (h_rad (ω (n + 1)) - 1 / 2) ^ 2 := by dsimp only [V]; rw [hrec]; ring
      rw [hexp]; dsimp only [G, A]; linarith only [hsq1, hξ_sq]
    have ha_b : ∃ M, ∀ ω, |a ω| ≤ M := ⟨1 / 16, fun ω ↦ (abs_of_nonneg (ha0 ω)).trans_le (ha16 ω)⟩
    have hce := condExp_piLE_le_integralOp (μ₀ := uniformBoolMeasure) κ_bias n
      (F := V (n + 1)) (G := G) (A := A) (ψ := h_rad) (Mψ := 1)
      ((hVm (n + 1)).mono (Filtration.piLE.le (n + 1)) le_rfl) ⟨_, hV_bdd (n + 1)⟩
      hGm (bdd_add (bdd_sub (bdd_mul ⟨_, hV_bdd n⟩ ⟨1, h12⟩)
        (bdd_mul (bdd_mul (bdd_mul ⟨_, fun _ ↦ le_rfl⟩ ha_b) ⟨1, h12⟩) ⟨_, hu_bdd n⟩))
        ⟨_, fun _ ↦ le_rfl⟩)
      hAm (bdd_mul (bdd_mul (bdd_mul ⟨_, fun _ ↦ le_rfl⟩ ha_b) ⟨1, h12⟩) ⟨_, hu_bdd n⟩)
      (measurable_of_countable (f := h_rad)) (fun b ↦ (abs_h_rad b).le) hle
    filter_upwards [hce] with ω hω
    refine hω.trans_eq ?_
    rw [κ_bias_integralOp_h_rad]; dsimp only [V, D, ξ, G, A, u, a]; simp only [Pi.zero_apply]
    cases hb : ω n
    · rw [show α_rand (n + 1) ω = 0 by simp [α_rand_succ, hb]]; ring
    · rw [show radDelta true = 1 / 2 from rfl]; ring
  obtain ⟨hD_ae, hV_ae⟩ := hASM.ae_summable_and_exists_tendsto (Filter.Eventually.of_forall fun _ ↦
    summable_zero) (Filter.Eventually.of_forall fun _ ↦ radWeight_sq_summable.mul_left 9)
  filter_upwards [hD_ae, hV_ae, ae_not_summable_α_rand] with ω hD_sum ⟨v, hv0, hV_lim⟩ hα_nsum
  have hv_eq : v = 0 := by
    by_contra hne
    have hv_pos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hne)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hV_lim.eventually (le_mem_nhds (half_lt_self hv_pos)))
    have hsum_shift : Summable (fun n ↦ α_rand (n + 1 + N) ω) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ α_rand_nonneg _ _) (fun n ↦ ?_)
        (((summable_nat_add_iff N).mpr hD_sum).mul_left v⁻¹)
      have hVn : v / 2 ≤ V (n + N) ω := hN (n + N) (Nat.le_add_left N n)
      have h1 : v * α_rand (n + N + 1) ω ≤ D (n + N) ω := by
        dsimp only [D]; nlinarith [α_rand_nonneg (n + N + 1) ω]
      rw [show α_rand (n + 1 + N) ω = v⁻¹ * (v * α_rand (n + N + 1) ω) by
        rw [Nat.add_right_comm n 1 N]; field_simp [hv_pos.ne']]
      exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hv0)
    exact hα_nsum ((summable_nat_add_iff (N + 1)).mp (by
      simpa only [Nat.add_assoc, Nat.add_comm 1 N] using hsum_shift))
  rw [hv_eq] at hV_lim; dsimp only [V] at hV_lim
  have habs_zero : Tendsto (fun n ↦ |(v_rand (n + 1) ω) 0 - 1 / 2|) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hV_lim.sqrt
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa only [Real.norm_eq_abs] using habs_zero))

private lemma popLoss_h_rad_formula (v : EuclideanSpace ℝ (Fin 1)) :
    sgdPopLoss ceK h_rad uniformBoolMeasure v = (v 0) ^ 2 + 1 := by
  rw [sgdPopLoss_def, uniformBoolMeasure_integral]
  simp only [sgdQuadLoss_apply, ceK_inner, h_rad_def, Bool.false_eq_true, ↓reduceIte]; ring

private lemma stepLoss_h_rad_eq_popLoss (t : ℕ) (v : EuclideanSpace ℝ (Fin 1)) :
    ∫ ω', sgdQuadLoss ceK h_rad (ω' t) v ∂(markovChainLaw uniformBoolMeasure κ_bias) =
      sgdPopLoss ceK h_rad uniformBoolMeasure v := by
  rw [sgdPopLoss_def]
  have hm : Measurable (fun b : Bool ↦ sgdQuadLoss ceK h_rad b v) := measurable_of_countable _
  have hmap : ∫ ω', sgdQuadLoss ceK h_rad (ω' t) v ∂(markovChainLaw uniformBoolMeasure κ_bias) =
      ∫ b, sgdQuadLoss ceK h_rad b v ∂((markovChainLaw uniformBoolMeasure κ_bias).map
        (fun ω' ↦ ω' t)) :=
    (integral_map (μ := markovChainLaw uniformBoolMeasure κ_bias)
      (φ := fun ω' : ℕ → Bool ↦ ω' t) (measurable_pi_apply t).aemeasurable
      hm.aestronglyMeasurable).symm
  rw [hmap, Measure.markovChainLaw_map_eval, invariant_κ_bias.pow_comp t]

/-- **Counterexample to the `ℱ_{t-1}`-predictable random-stepsize reading of Proposition 2.1**:
even on the Doeblin uniformly geometrically ergodic 2-state Markov chain `(Bool, uniformBoolMeasure,
κ_bias)` with `κ_bias b {b} = 3 / 4`, `κ_bias b {!b} = 1 / 4`, `IsDoeblinMinorized κ_bias (1 / 2)
uniformBoolMeasure`, `tvDist ((κ_bias ^ t) s) uniformBoolMeasure ≤ 2 * (1 / 2)^t`, bounded
features `ceK _ = !₂[1]` and targets `h_rad b = ±1`, and strictly `ℱ_{t-1}`-predictable random
step sizes `α_rand` (`α_rand 0 = 0`, `α_rand (t + 1)` is `Filtration.piLE t`-measurable)
satisfying `0 ≤ α_rand t ω`, `∑ α_rand t ω ^ 2 < ∞` everywhere, and `∑ α_rand t ω = ∞` a.s.,
the SGD iterates converge a.s. to `(1 / 2) !₂[1]` so `G(v_t) → 5 / 4` and `G_t(v_t) → 5 / 4` a.s.,
whereas `min_v G(v) = G(0) = 1`. -/
theorem prop_sgd_random_alpha_counterexample :
    let P : Measure (ℕ → Bool) := markovChainLaw uniformBoolMeasure κ_bias
    HasLaw (fun (ω : ℕ → Bool) (t : ℕ) ↦ ω t) (markovChainLaw uniformBoolMeasure κ_bias) P ∧
      κ_bias.Invariant uniformBoolMeasure ∧
      IsDoeblinMinorized κ_bias (1 / 2) uniformBoolMeasure ∧
      (∀ b : Bool, κ_bias b {b} = 3 / 4 ∧ κ_bias b {!b} = 1 / 4) ∧
      (∀ (t : ℕ) (s : Bool), tvDist ((κ_bias ^ t) s) uniformBoolMeasure ≤ 2 * (1 / 2 : ℝ) ^ t) ∧
      (∀ s, ‖ceK s‖ ≤ 1) ∧ (∀ s, |h_rad s| ≤ 1) ∧
      (α_rand 0 = 0 ∧ ∀ t, Measurable[Filtration.piLE t] (α_rand (t + 1))) ∧
      (∀ t ω, 0 ≤ α_rand t ω) ∧ (∀ ω, Summable (fun t ↦ α_rand t ω ^ 2)) ∧
      (∀ᵐ ω ∂P, ¬ Summable (fun t ↦ α_rand t ω)) ∧
      (∀ v, sgdPopLoss ceK h_rad uniformBoolMeasure 0 ≤
        sgdPopLoss ceK h_rad uniformBoolMeasure v) ∧
      sgdPopLoss ceK h_rad uniformBoolMeasure 0 = 1 ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ (v_rand t ω) 0) atTop (𝓝 (1 / 2))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ sgdPopLoss ceK h_rad uniformBoolMeasure (v_rand t ω))
        atTop (𝓝 (5 / 4))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ ∫ ω', sgdQuadLoss ceK h_rad (ω' t) (v_rand t ω) ∂P)
        atTop (𝓝 (5 / 4))) ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun t ↦ sgdPopLoss ceK h_rad uniformBoolMeasure (v_rand t ω))
        atTop (𝓝 (sgdPopLoss ceK h_rad uniformBoolMeasure 0))) ∧
      ¬ (∀ᵐ ω ∂P, Tendsto (fun t ↦ ∫ ω', sgdQuadLoss ceK h_rad (ω' t) (v_rand t ω) ∂P)
        atTop (𝓝 (sgdPopLoss ceK h_rad uniformBoolMeasure 0))) := by
  dsimp only
  let P : Measure (ℕ → Bool) := markovChainLaw uniformBoolMeasure κ_bias
  have hK1 (s) : ‖ceK s‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; simp [ceK]
  have hsq_sum (ω) : Summable (fun t ↦ α_rand t ω ^ 2) := (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun n ↦ pow_le_pow_left₀ (α_rand_nonneg _ _) (α_rand_succ_le_radWeight n ω) 2)
      radWeight_sq_summable
  have hmin (v) : sgdPopLoss ceK h_rad uniformBoolMeasure 0 ≤
      sgdPopLoss ceK h_rad uniformBoolMeasure v := by
    rw [popLoss_h_rad_formula, popLoss_h_rad_formula]; simp only [PiLp.zero_apply]
    linarith [sq_nonneg (v 0)]
  have hmin_val : sgdPopLoss ceK h_rad uniformBoolMeasure 0 = 1 := by
    rw [popLoss_h_rad_formula]; simp
  have hpop_conv : ∀ᵐ ω ∂P, Tendsto
      (fun t ↦ sgdPopLoss ceK h_rad uniformBoolMeasure (v_rand t ω)) atTop (𝓝 (5 / 4)) := by
    filter_upwards [ae_tendsto_v_rand_coord] with ω hω
    simp_rw [popLoss_h_rad_formula]
    convert (hω.pow 2).add (tendsto_const_nhds (x := (1 : ℝ))) using 2; norm_num
  have hstep_conv : ∀ᵐ ω ∂P, Tendsto
      (fun t ↦ ∫ ω', sgdQuadLoss ceK h_rad (ω' t) (v_rand t ω) ∂P) atTop (𝓝 (5 / 4)) := by
    dsimp only [P]; simp_rw [stepLoss_h_rad_eq_popLoss]; exact hpop_conv
  have hnot_pop : ¬ (∀ᵐ ω ∂P, Tendsto
      (fun t ↦ sgdPopLoss ceK h_rad uniformBoolMeasure (v_rand t ω))
      atTop (𝓝 (sgdPopLoss ceK h_rad uniformBoolMeasure 0))) := fun hbad ↦ by
    obtain ⟨ω, h1, h2⟩ := (hpop_conv.and hbad).exists
    have heq := tendsto_nhds_unique h1 h2; rw [hmin_val] at heq; norm_num at heq
  have hnot_step : ¬ (∀ᵐ ω ∂P, Tendsto
      (fun t ↦ ∫ ω', sgdQuadLoss ceK h_rad (ω' t) (v_rand t ω) ∂P)
      atTop (𝓝 (sgdPopLoss ceK h_rad uniformBoolMeasure 0))) := fun hbad ↦ by
    obtain ⟨ω, h1, h2⟩ := (hstep_conv.and hbad).exists
    have heq := tendsto_nhds_unique h1 h2; rw [hmin_val] at heq; norm_num at heq
  exact ⟨HasLaw.id, invariant_κ_bias, isDoeblinMinorized_κ_bias,
    fun b ↦ ⟨κ_bias_apply_self b, κ_bias_apply_not b⟩, tvDist_pow_κ_bias_le, hK1,
    fun s ↦ (abs_h_rad s).le, ⟨funext α_rand_zero, measurable_α_rand_succ⟩, α_rand_nonneg,
    hsq_sum, ae_not_summable_α_rand, hmin, hmin_val, ae_tendsto_v_rand_coord, hpop_conv,
    hstep_conv, hnot_pop, hnot_step⟩

end CounterexampleRandomAlphaProp21

end

end Papers.arxiv_2408_00991

end
