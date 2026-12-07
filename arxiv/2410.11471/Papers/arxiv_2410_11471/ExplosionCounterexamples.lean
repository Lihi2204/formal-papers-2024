module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471v1, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries

/-!
# Explosion and Domain-Regularity Counterexamples for Stochastic Reaction Networks

Genuine-carrier counterexamples on `ReactionNetwork` for Badolle–Gupta–Khammash
(`arXiv:2410.11471v1`, `main.tex`, Sections 2 and 4) under standard Lean axioms:

1. **Neighborhood explosion under pointwise Assumption 2.1**: `cubicBirthNet` satisfies all
   standing stochastic reaction network conditions together with `SatisfiesPropensityDynkinAt` and
   `SatisfiesPropensityRegularityLiteral` at $\theta = 0$, yet explodes almost surely at every
   perturbed parameter $\xi \ne 0$.
2. **Local vs. global $C^3$ domain for rational Hill propensities**: `hillPropensity` fails global
   $C^3$ regularity on $\mathbb{R}^4$ (`toggleSwitchLiteralNotGlobalC3`), while satisfying
   `ContDiffOn ℝ 3` on the positive orthant and `SatisfiesPropensityRegularityOn` on compactly
   contained parameter boxes.

## Main declarations

* `Papers.arxiv_2410_11471.cubicBirthNet`
* `Papers.arxiv_2410_11471.cubicBirthNet_satisfiesPropensityDynkinAt_zero`
* `Papers.arxiv_2410_11471.cubicBirthNet_satisfiesPropensityRegularityLiteral_zero`
* `Papers.arxiv_2410_11471.cubicBirthNet_ae_not_tendsto_jumpTime`
* `Papers.arxiv_2410_11471.cubicBirthNet_exists_exploding_in_paramBox`
* `Papers.arxiv_2410_11471.hillPropensity`
* `Papers.arxiv_2410_11471.hillBirthNet`
* `Papers.arxiv_2410_11471.toggleSwitchLiteralNotGlobalC3`
* `Papers.arxiv_2410_11471.hillBirthNet_not_satisfiesPropensityRegularityLiteral`
* `Papers.arxiv_2410_11471.contDiffOn_hillPropensity_posOrthant`
* `Papers.arxiv_2410_11471.hillBirthNet_satisfiesRegularityOn_paramBox`

## Source correspondence

* `main.tex`:
  * Section 2, Assumption 2.1 (`main.tex:206-220`): `cubicBirthNet` shows pointwise
    linear growth at $\theta$ alone allows explosion on every neighborhood of $\theta$.
  * Section 4, Example 4.2, Eqs. (39)–(40) (`main.tex:854-862`): `toggleSwitchLiteralNotGlobalC3`
    shows rational Hill propensities require domain-restricted $C^3$ regularity on the positive
    orthant.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Neighborhood Explosion Under Pointwise Linear Growth -/

/-- One-species, one-reaction, one-parameter birth network $\emptyset \to \mathbf{S_1}$ with
propensity $\lambda_0(x, \xi) = \xi_0^2 (x_0 + 1)^3$. -/
def cubicBirthNet : ReactionNetwork 1 1 1 where
  stoich := fun _ _ ↦ 1
  propensity := fun _ x ξ ↦ (ξ 0) ^ 2 * ((x 0 : ℝ) + 1) ^ 3

theorem cubicBirthNet_def :
    cubicBirthNet =
      { stoich := fun _ _ ↦ 1
        propensity := fun _ x ξ ↦ (ξ 0) ^ 2 * ((x 0 : ℝ) + 1) ^ 3 } := by rfl

@[simp, grind =]
theorem cubicBirthNet_stoich (k : Fin 1) (c : Fin 1) :
    cubicBirthNet.stoich k c = 1 := by rfl

@[simp, grind =]
theorem cubicBirthNet_propensity (k : Fin 1) (x : Fin 1 → ℕ) (ξ : Fin 1 → ℝ) :
    cubicBirthNet.propensity k x ξ = (ξ 0) ^ 2 * ((x 0 : ℝ) + 1) ^ 3 := by rfl

/-- Nonnegativity of `cubicBirthNet` propensities at all channels, states, and parameters. -/
theorem cubicBirthNet_propensity_nonneg (k : Fin 1) (x : Fin 1 → ℕ) (ξ : Fin 1 → ℝ) :
    0 ≤ cubicBirthNet.propensity k x ξ := by
  rw [cubicBirthNet_propensity]; positivity

/-- Stoichiometric admissibility of `cubicBirthNet` at all channels and states. -/
theorem cubicBirthNet_isAdmissibleStep (k : Fin 1) (x : Fin 1 → ℕ) :
    IsAdmissibleStep (cubicBirthNet.stoich k) x := by
  rw [isAdmissibleStep_iff]; intro c; simp only [cubicBirthNet_stoich]; omega

/-- `cubicBirthNet` satisfies the pointwise propensity condition at $\theta = 0$. -/
theorem cubicBirthNet_satisfiesPropensityDynkinAt_zero :
    cubicBirthNet.SatisfiesPropensityDynkinAt 0 := by
  rw [ReactionNetwork.satisfiesPropensityDynkinAt_def]
  refine ⟨fun k x _ ↦ cubicBirthNet_isAdmissibleStep k x, 1, one_pos, fun x ↦ ?_⟩
  simp only [cubicBirthNet_propensity, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_mul, Finset.sum_const_zero]
  positivity

private lemma partialDeriv_cubicBirth (k : Fin 1) (x : Fin 1 → ℕ) (ξ : Fin 1 → ℝ) :
    partialDeriv 0 (cubicBirthNet.propensity k x) ξ = 2 * ((x 0 : ℝ) + 1) ^ 3 * ξ 0 := by
  rw [partialDeriv_apply]
  have hlin : HasDerivAt (fun s : ℝ ↦ ξ 0 + s * 1) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (ξ 0)
  have hsq : HasDerivAt (fun s : ℝ ↦ (ξ 0 + s * 1) ^ 2 * ((x 0 : ℝ) + 1) ^ 3)
      ((2 * (ξ 0 + 0 * 1) ^ (2 - 1) * 1) * ((x 0 : ℝ) + 1) ^ 3) 0 := (hlin.pow 2).mul_const _
  have heq : (fun s : ℝ ↦ cubicBirthNet.propensity k x (ξ + s • Pi.single 0 (1 : ℝ))) =
      fun s : ℝ ↦ (ξ 0 + s * 1) ^ 2 * ((x 0 : ℝ) + 1) ^ 3 := by
    ext s; simp [cubicBirthNet_propensity]
  rw [heq, hsq.deriv]; ring

private lemma partialDeriv2_cubicBirth (k : Fin 1) (x : Fin 1 → ℕ) (ξ : Fin 1 → ℝ) :
    partialDeriv2 0 0 (cubicBirthNet.propensity k x) ξ = 2 * ((x 0 : ℝ) + 1) ^ 3 := by
  rw [partialDeriv2_apply, partialDeriv_apply]
  have heq : (fun s : ℝ ↦ partialDeriv 0 (cubicBirthNet.propensity k x)
      (ξ + s • Pi.single 0 (1 : ℝ))) = fun s : ℝ ↦ 2 * ((x 0 : ℝ) + 1) ^ 3 * (ξ 0 + s) := by
    ext s; rw [partialDeriv_cubicBirth]; simp
  have hd : HasDerivAt (fun s : ℝ ↦ 2 * ((x 0 : ℝ) + 1) ^ 3 * (ξ 0 + s))
      (2 * ((x 0 : ℝ) + 1) ^ 3 * 1) 0 := ((hasDerivAt_id (0 : ℝ)).const_add (ξ 0)).const_mul _
  rw [heq, hd.deriv, mul_one]

private lemma partialDeriv3_cubicBirth (k : Fin 1) (x : Fin 1 → ℕ) (ξ : Fin 1 → ℝ) :
    partialDeriv3 0 0 0 (cubicBirthNet.propensity k x) ξ = 0 := by
  rw [partialDeriv3_apply, partialDeriv_apply]
  have heq : (fun s : ℝ ↦ partialDeriv2 0 0 (cubicBirthNet.propensity k x)
      (ξ + s • Pi.single 0 (1 : ℝ))) = fun _ : ℝ ↦ 2 * ((x 0 : ℝ) + 1) ^ 3 :=
    funext fun _ ↦ partialDeriv2_cubicBirth k x _
  rw [heq, deriv_const]

/-- `cubicBirthNet` satisfies the literal regularity condition at $\theta = 0$ for $(0, 0)$. -/
theorem cubicBirthNet_satisfiesPropensityRegularityLiteral_zero :
    cubicBirthNet.SatisfiesPropensityRegularityLiteral 0 0 0 := by
  rw [ReactionNetwork.satisfiesPropensityRegularityLiteral_def]
  refine ⟨fun k x ↦ ?_, fun k ↦ ?_, fun k ↦ ⟨1, one_pos, 0, le_rfl, 0, le_rfl, fun x ξ _ ↦ ?_⟩⟩
  · change ContDiff ℝ 3 (fun ξ : Fin 1 → ℝ ↦ (ξ 0) ^ 2 * ((x 0 : ℝ) + 1) ^ 3); fun_prop
  · rw [hasPolyGrowth_iff_nat_pow]
    refine ⟨2, by positivity, 3, fun x ↦ ?_⟩
    rw [partialDeriv2_cubicBirth, abs_of_nonneg (by positivity)]
    have hsn : (stateNorm x : ℝ) = (x 0 : ℝ) := by simp [stateNorm_apply]
    rw [hsn]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (x 0 : ℝ) + 1) 3]
  · rw [partialDeriv3_cubicBirth, abs_zero, max_self]; positivity

/-- At every nonzero parameter $\xi \ne 0$, the CTMC law of `cubicBirthNet` started at $0$
explodes almost surely (`jumpTime ω` fails to diverge to $\infty$). -/
theorem cubicBirthNet_ae_not_tendsto_jumpTime {ξ : Fin 1 → ℝ} (hξ : ξ ≠ 0) :
    ∀ᵐ ω ∂cubicBirthNet.srnLaw ξ 0, ¬ Tendsto (ProbabilityTheory.jumpTime ω) atTop (𝓝 ⊤) := by
  have hξ0 : ξ 0 ≠ 0 := fun h0 ↦ hξ (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
  let st : ℕ → (Fin 1 → ℕ) := fun n _ ↦ n
  have hjump : ∀ n : ℕ, cubicBirthNet.srnJumpMap 0 (st n) = st (n + 1) := fun n ↦ by
    ext c; rw [ReactionNetwork.srnJumpMap_apply]
    have hz := displaceState_apply_of_admissible (cubicBirthNet_isAdmissibleStep 0 (st n)) c
    dsimp only [st] at hz ⊢; rw [cubicBirthNet_stoich] at hz; omega
  let Δ := cubicBirthNet.srnJumpMap
  let Φ := cubicBirthNet.srnRate ξ
  let x₀ : Fin 1 → ℕ := 0
  let P := ProbabilityTheory.jumpChainLaw Δ Φ x₀
  have hrate : ∀ n : ℕ, ProbabilityTheory.totalJumpRate Φ (st n) =
      (ξ 0) ^ 2 * ((n : ℝ) + 1) ^ 3 := fun n ↦ by
    simp [Φ, ProbabilityTheory.totalJumpRate_apply, st]
  have hrpos : ∀ n : ℕ, 0 < ProbabilityTheory.totalJumpRate Φ (st n) := fun n ↦ by
    rw [hrate n]; have := sq_pos_of_ne_zero hξ0; positivity
  have hstate : ∀ n : ℕ, ∀ᵐ ω ∂P, (ω n).1 = st n := fun n ↦ by
    induction n with
    | zero =>
      filter_upwards [ProbabilityTheory.jumpChainLaw_ae_eval_zero Δ Φ x₀] with ω h0
      rw [h0]; rfl
    | succ n ih =>
      rw [ae_iff]
      have hm_set : MeasurableSet
          {q : ((Fin 1 → ℕ) × ℝ≥0∞) × ((Fin 1 → ℕ) × ℝ≥0∞) | q.2.1 ≠ st (n + 1)} :=
        (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).compl
      rw [show {ω : ℕ → (Fin 1 → ℕ) × ℝ≥0∞ | ¬ (ω (n + 1)).1 = st (n + 1)} =
          (fun ω : ℕ → (Fin 1 → ℕ) × ℝ≥0∞ ↦ (ω n, ω (n + 1))) ⁻¹'
            {q | q.2.1 ≠ st (n + 1)} from rfl,
        ← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hm_set,
        show P = ProbabilityTheory.jumpChainLaw Δ Φ x₀ from rfl,
        ProbabilityTheory.jumpChainLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ,
        Measure.compProd_apply hm_set]
      refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hm_set)).mpr ?_
      filter_upwards [(ae_iff.mpr (by
        rw [Measure.map_apply (measurable_pi_apply n)
          (measurableSet_eq_fun measurable_fst measurable_const).compl]
        exact ae_iff.mp ih))] with p hp
      have hdir : ProbabilityTheory.jumpStepKernel Δ Φ (st n) = Measure.dirac (st (n + 1)) := by
        refine Measure.ext_of_singleton fun y ↦ ?_
        rw [ProbabilityTheory.jumpStepKernel_apply_singleton (Δ := Δ) (Φ := Φ) (x := st n)
            (fun i ↦ by
              dsimp only [Φ]; rw [ReactionNetwork.srnRate_apply]
              exact cubicBirthNet_propensity_nonneg i (st n) ξ),
          ite_eq_left_iff.mpr fun h ↦ absurd (hrpos n) h, Fintype.sum_unique,
          Measure.dirac_apply' _ (measurableSet_singleton y), show default = (0 : Fin 1) from rfl,
          show Δ 0 (st n) = st (n + 1) from hjump n,
          show Φ 0 (st n) = ProbabilityTheory.totalJumpRate Φ (st n) from by
            rw [hrate n]; dsimp only [Φ]
            rw [ReactionNetwork.srnRate_apply, cubicBirthNet_propensity],
          div_self (hrpos n).ne', ENNReal.ofReal_one]
        by_cases hy : st (n + 1) = y <;> simp [hy]
      rw [show Prod.mk p ⁻¹' {q : ((Fin 1 → ℕ) × ℝ≥0∞) × ((Fin 1 → ℕ) × ℝ≥0∞) |
            q.2.1 ≠ st (n + 1)} = ({st (n + 1)}ᶜ : Set (Fin 1 → ℕ)) ×ˢ Set.univ from by ext; simp,
        ProbabilityTheory.jumpChainKernel_apply, hp, hdir, Measure.prod_prod]
      simp
  have hwait : ∀ n : ℕ, ∫⁻ ω, (ω (n + 1)).2 ∂P =
      ENNReal.ofReal (((ξ 0) ^ 2 * ((n : ℝ) + 1) ^ 3)⁻¹) := fun n ↦ by
    have hmap := lintegral_map (μ := P)
      (f := fun q : ((Fin 1 → ℕ) × ℝ≥0∞) × ((Fin 1 → ℕ) × ℝ≥0∞) ↦ q.2.2)
      (g := fun ω : ℕ → (Fin 1 → ℕ) × ℝ≥0∞ ↦ (ω n, ω (n + 1)))
      (measurable_snd.comp measurable_snd)
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
    rw [← hmap, show P = ProbabilityTheory.jumpChainLaw Δ Φ x₀ from rfl,
      ProbabilityTheory.jumpChainLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.lintegral_compProd
        (f := fun q : ((Fin 1 → ℕ) × ℝ≥0∞) × ((Fin 1 → ℕ) × ℝ≥0∞) ↦ q.2.2)
        (measurable_snd.comp measurable_snd)]
    have hmn : ∀ᵐ p ∂Measure.map (fun x : ℕ → (Fin 1 → ℕ) × ℝ≥0∞ ↦ x n)
        (TauCeti.Probability.markovChainLaw (Measure.dirac (x₀, (0 : ℝ≥0∞)))
          (ProbabilityTheory.jumpChainKernel Δ Φ)), p.1 = st n := by
      rw [ae_iff, Measure.map_apply (measurable_pi_apply n)
        (measurableSet_eq_fun measurable_fst measurable_const).compl]
      exact ae_iff.mp (hstate n)
    have hwait_ae : (fun p : (Fin 1 → ℕ) × ℝ≥0∞ ↦ ∫⁻ q : (Fin 1 → ℕ) × ℝ≥0∞, (p, q).2.2
        ∂ProbabilityTheory.jumpChainKernel Δ Φ p) =ᵐ[Measure.map (fun x ↦ x n)
          (TauCeti.Probability.markovChainLaw (Measure.dirac (x₀, (0 : ℝ≥0∞)))
            (ProbabilityTheory.jumpChainKernel Δ Φ))]
        fun _ ↦ ENNReal.ofReal (((ξ 0) ^ 2 * ((n : ℝ) + 1) ^ 3)⁻¹) := by
      filter_upwards [hmn] with p hp
      let r := ProbabilityTheory.totalJumpRate Φ (st n)
      have hr : 0 < r := hrpos n
      rw [ProbabilityTheory.jumpChainKernel_apply, hp,
        lintegral_prod_symm _ measurable_snd.aemeasurable,
        show (fun y : ℝ≥0∞ ↦ ∫⁻ _ : Fin 1 → ℕ, y ∂ProbabilityTheory.jumpStepKernel Δ Φ (st n)) =
          fun y : ℝ≥0∞ ↦ y from funext fun y ↦ by simp,
        ProbabilityTheory.waitingKernel_apply_pos hr,
        lintegral_map (f := fun y : ℝ≥0∞ ↦ y) measurable_id measurable_coe_nnreal_ennreal,
        TauCeti.Probability.nnrealExpMeasure_def,
        lintegral_map (f := fun u : ℝ≥0 ↦ (u : ℝ≥0∞)) measurable_coe_nnreal_ennreal
          measurable_real_toNNReal,
        show (∫⁻ u : ℝ, ((u.toNNReal : ℝ≥0) : ℝ≥0∞) ∂expMeasure r) =
            ∫⁻ u : ℝ, ENNReal.ofReal u ∂expMeasure r from
          lintegral_congr_ae ((TauCeti.Probability.ae_pos_expMeasure r).mono fun u hu ↦ by
            dsimp only; rw [ENNReal.ofReal_eq_coe_nnreal, Real.toNNReal_of_nonneg hu.le])]
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((TauCeti.Probability.integrable_pow_expMeasure hr 1).congr
            (ae_of_all _ fun x ↦ pow_one x))
          ((TauCeti.Probability.ae_pos_expMeasure r).mono fun _ h ↦ h.le),
        TauCeti.Probability.integral_id_expMeasure hr,
        show r = (ξ 0) ^ 2 * ((n : ℝ) + 1) ^ 3 from hrate n]
    rw [lintegral_congr_ae hwait_ae, lintegral_const,
      Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  have hm_w : ∀ n : ℕ, AEMeasurable (fun ω : ℕ → (Fin 1 → ℕ) × ℝ≥0∞ ↦ (ω (n + 1)).2) P :=
    fun n ↦ (measurable_snd.comp (measurable_pi_apply (n + 1))).aemeasurable
  have hsum_real : Summable (fun n : ℕ ↦ ((ξ 0) ^ 2 * ((n : ℝ) + 1) ^ 3)⁻¹) := by
    have hp3 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
    refine (hp3.mul_left (((ξ 0) ^ 2)⁻¹)).congr fun n ↦ ?_
    push_cast; rw [mul_inv]
  have htsum : ∫⁻ ω, (∑' n : ℕ, (ω (n + 1)).2) ∂P < ⊤ := by
    rw [lintegral_tsum hm_w]; simp_rw [hwait]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  rw [ReactionNetwork.srnLaw_def]
  filter_upwards [ae_lt_top
    (Measurable.tsum fun n ↦ measurable_snd.comp (measurable_pi_apply (n + 1))) htsum.ne] with
    ω hω htend
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hω.ne
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_top_iff_nat.mp htend M)
  exact (hM.trans (hN N le_rfl)).not_ge
    (ProbabilityTheory.jumpTime_def ω N ▸ sum_le_tsum _)

/-- Every open box `paramBox 0 ε` (`ε > 0`) around $\theta = 0$ contains a perturbed parameter
at which `cubicBirthNet` explodes almost surely. -/
theorem cubicBirthNet_exists_exploding_in_paramBox {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ ∈ paramBox (0 : Fin 1 → ℝ) ε, ξ ≠ 0 ∧
      ∀ᵐ ω ∂cubicBirthNet.srnLaw ξ 0, ¬ Tendsto (ProbabilityTheory.jumpTime ω) atTop (𝓝 ⊤) := by
  let ξ : Fin 1 → ℝ := fun _ ↦ ε / 2
  have hmem : ξ ∈ paramBox (0 : Fin 1 → ℝ) ε := by
    rw [mem_paramBox_iff]; intro m
    simp only [ξ, Pi.zero_apply, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have hne : ξ ≠ 0 := fun h ↦ by have h0 : ξ 0 = 0 := congrFun h 0; dsimp [ξ] at h0; linarith
  exact ⟨ξ, hmem, hne, cubicBirthNet_ae_not_tendsto_jumpTime hne⟩

/-! ### 2. Toggle Switch Rational Hill Propensity Smoothness Domain -/

/-- Rational Hill propensity $\lambda(x, \xi) = \frac{\xi_0}{\xi_1 + x_1^{\xi_2}} + \xi_3$ of the
genetic toggle switch reaction network. -/
def hillPropensity (x : Fin 2 → ℕ) (ξ : Fin 4 → ℝ) : ℝ :=
  ξ 0 / (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) + ξ 3

theorem hillPropensity_def (x : Fin 2 → ℕ) :
    hillPropensity x = fun ξ ↦ ξ 0 / (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) + ξ 3 := by rfl

@[simp, grind =]
theorem hillPropensity_apply (x : Fin 2 → ℕ) (ξ : Fin 4 → ℝ) :
    hillPropensity x ξ = ξ 0 / (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) + ξ 3 := by rfl

/-- Single-channel toggle-switch birth network $\emptyset \to \mathbf{S_1}$ with rational Hill
propensity `hillPropensity`. -/
def hillBirthNet : ReactionNetwork 2 1 4 where
  stoich := fun _ ↦ ![1, 0]
  propensity := fun _ ↦ hillPropensity

@[simp, grind =]
theorem hillBirthNet_stoich (k : Fin 1) : hillBirthNet.stoich k = ![1, 0] := by rfl

theorem hillBirthNet_propensity_eq (k : Fin 1) (x : Fin 2 → ℕ) :
    hillBirthNet.propensity k x = hillPropensity x := by rfl

@[simp, grind =]
theorem hillBirthNet_propensity (k : Fin 1) (x : Fin 2 → ℕ) (ξ : Fin 4 → ℝ) :
    hillBirthNet.propensity k x ξ = hillPropensity x ξ := by rfl

/-- The toggle-switch Hill propensity `hillPropensity` fails global $C^3$ regularity on all of
$\mathbb{R}^4$ (discontinuous along $\xi_1 = -1$ at $x = (0, 1)$). -/
theorem toggleSwitchLiteralNotGlobalC3 :
    ¬ ContDiff ℝ 3 (hillPropensity ![0, 1]) := by
  intro hcd
  have hcont : Continuous (fun t : ℝ ↦ hillPropensity ![0, 1] ![1, -1 + t, 0, 0]) :=
    hcd.continuous.comp (by fun_prop)
  have heq : (fun t : ℝ ↦ hillPropensity ![0, 1] ![1, -1 + t, 0, 0]) = fun t : ℝ ↦ t⁻¹ := by
    ext t; simp [hillPropensity_apply]
  rw [heq] at hcont
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt 1 one_pos
  let t₀ : ℝ := min (δ / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ) (by norm_num)
  have hdist : dist t₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hlt := hball hdist
  rw [Real.dist_eq, inv_zero, sub_zero, abs_of_pos (inv_pos.mpr ht₀_pos)] at hlt
  have hge : (2 : ℝ) ≤ t₀⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) ht₀_pos]; exact (min_le_right _ _).trans (by norm_num)
  linarith

/-- Consequently, `hillBirthNet` violates `SatisfiesPropensityRegularityLiteral` at every
parameter $\theta \in \mathbb{R}^4$ and every index pair $(i, j)$. -/
theorem hillBirthNet_not_satisfiesPropensityRegularityLiteral (θ : Fin 4 → ℝ) (i j : Fin 4) :
    ¬ hillBirthNet.SatisfiesPropensityRegularityLiteral θ i j := by
  rw [ReactionNetwork.satisfiesPropensityRegularityLiteral_def]
  exact fun h ↦ toggleSwitchLiteralNotGlobalC3 (h.1 0 ![0, 1])

/-- On the open positive orthant $\{\xi \in \mathbb{R}^4 : \forall m, 0 < \xi_m\}$,
`hillPropensity x` is $C^3$ (`ContDiffOn ℝ 3`) at every state $x \in \mathbb{N}^2$. -/
theorem contDiffOn_hillPropensity_posOrthant (x : Fin 2 → ℕ) :
    ContDiffOn ℝ 3 (hillPropensity x) {ξ : Fin 4 → ℝ | ∀ m, 0 < ξ m} := by
  let U : Set (Fin 4 → ℝ) := {ξ | ∀ m, 0 < ξ m}
  have hc : ∀ m : Fin 4, ContDiff ℝ 3 (fun ξ : Fin 4 → ℝ ↦ ξ m) := fun m ↦ by fun_prop
  by_cases hx : x 1 = 0
  · have hbase : ContDiffOn ℝ 3 (fun ξ : Fin 4 → ℝ ↦ ξ 0 / ξ 1 + ξ 3) U :=
      (((hc 0).contDiffOn.div (hc 1).contDiffOn fun ξ hξ ↦ (hξ 1).ne')).add (hc 3).contDiffOn
    exact hbase.congr fun ξ hξ ↦ by simp [hillPropensity_apply, hx, Real.zero_rpow (hξ 2).ne']
  · have hx_pos : 0 < (x 1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)
    have hrpow_eq : hillPropensity x =
        fun ξ ↦ ξ 0 / (ξ 1 + Real.exp (Real.log (x 1 : ℝ) * ξ 2)) + ξ 3 := by
      ext ξ; simp [hillPropensity_apply, Real.rpow_def_of_pos hx_pos]
    rw [hrpow_eq]
    have hexp_cd : ContDiff ℝ 3 (fun ξ : Fin 4 → ℝ ↦
        Real.exp (Real.log (x 1 : ℝ) * ξ 2)) := by fun_prop
    exact (((hc 0).contDiffOn.div ((hc 1).contDiffOn.add hexp_cd.contDiffOn) fun ξ hξ ↦ by
      linarith [hξ 1, Real.exp_pos (Real.log (x 1 : ℝ) * ξ 2)])).add (hc 3).contDiffOn

/-- On any compactly contained positive parameter box `paramBox θ ε` (`0 < ε` and `∀ m, ε < θ m`),
`hillBirthNet` satisfies both `SatisfiesPropensityDynkinOn` and
`SatisfiesPropensityRegularityOn` for $(0, 1)$. -/
theorem hillBirthNet_satisfiesRegularityOn_paramBox {θ : Fin 4 → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hθ : ∀ m : Fin 4, ε < θ m) :
    hillBirthNet.SatisfiesPropensityDynkinOn (paramBox θ ε) ∧
      hillBirthNet.SatisfiesPropensityRegularityOn (paramBox θ ε) 0 1 := by
  let δ : ℝ := θ 1 - ε
  have hδ : 0 < δ := sub_pos.mpr (hθ 1)
  have hpos_mem : ∀ ξ ∈ paramBox θ ε, ∀ m : Fin 4, 0 < ξ m := fun ξ hξ m ↦ by
    linarith [(abs_lt.mp (mem_paramBox_iff.mp hξ m)).1, hθ m]
  have hξ1_lb : ∀ ξ ∈ paramBox θ ε, δ ≤ ξ 1 := fun ξ hξ ↦ by
    dsimp [δ]; linarith [(abs_lt.mp (mem_paramBox_iff.mp hξ 1)).1]
  have hξ_ub : ∀ ξ ∈ paramBox θ ε, ∀ m : Fin 4, ξ m ≤ θ m + ε := fun ξ hξ m ↦ by
    linarith [(abs_lt.mp (mem_paramBox_iff.mp hξ m)).2]
  constructor
  · rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
    refine ⟨fun k x ξ hξ ↦ ?_, fun k x _ _ _ ↦ ?_,
      (θ 0 + ε) / δ + (θ 3 + ε) + 1, ?_, fun x ξ hξ ↦ ?_⟩
    · rw [hillBirthNet_propensity, hillPropensity_apply]
      have := (hpos_mem ξ hξ 0).le; have := hpos_mem ξ hξ 1; have := (hpos_mem ξ hξ 3).le
      have := Real.rpow_nonneg (Nat.cast_nonneg (x 1)) (ξ 2); positivity
    · rw [isAdmissibleStep_iff]; intro c; fin_cases c <;> simp; omega
    · have := lt_trans hε (hθ 0); have := lt_trans hε (hθ 3); positivity
    · have hsum_le : (∑ k ∈ positiveDriftSet hillBirthNet.stoich,
          hillBirthNet.propensity k x ξ) ≤ hillPropensity x ξ := by
        calc ∑ k ∈ positiveDriftSet hillBirthNet.stoich, hillBirthNet.propensity k x ξ
            ≤ ∑ k : Fin 1, hillBirthNet.propensity k x ξ :=
              Finset.sum_le_univ_sum_of_nonneg fun k ↦ by
                rw [hillBirthNet_propensity, hillPropensity_apply]
                have := (hpos_mem ξ hξ 0).le; have := hpos_mem ξ hξ 1
                have := (hpos_mem ξ hξ 3).le
                have := Real.rpow_nonneg (Nat.cast_nonneg (x 1)) (ξ 2); positivity
          _ = hillPropensity x ξ := by simp
      have hden : δ ≤ ξ 1 + (x 1 : ℝ) ^ (ξ 2) := by
        linarith [hξ1_lb ξ hξ, Real.rpow_nonneg (Nat.cast_nonneg (x 1)) (ξ 2)]
      have hdiv : ξ 0 / (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) ≤ (θ 0 + ε) / δ :=
        div_le_div₀ (by linarith [hθ 0]) (hξ_ub ξ hξ 0) hδ hden
      have hprop_le : hillPropensity x ξ ≤ (θ 0 + ε) / δ + (θ 3 + ε) := by
        rw [hillPropensity_apply]; linarith [hξ_ub ξ hξ 3]
      have hC_nn : 0 ≤ (θ 0 + ε) / δ + (θ 3 + ε) + 1 := by
        have := lt_trans hε (hθ 0); have := lt_trans hε (hθ 3); positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]
  · rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]
    have hpd0 : ∀ x : Fin 2 → ℕ, ∀ ξ : Fin 4 → ℝ, 0 < ξ 1 →
        partialDeriv 0 (hillPropensity x) ξ = 1 / (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) := fun x ξ h1 ↦ by
      rw [partialDeriv_apply]
      have heq : (fun s : ℝ ↦ hillPropensity x (ξ + s • Pi.single 0 (1 : ℝ))) =
          fun s : ℝ ↦ (ξ 0 + s) * (ξ 1 + (x 1 : ℝ) ^ (ξ 2))⁻¹ + ξ 3 := by
        ext s; simp [hillPropensity_apply, div_eq_mul_inv]
      have hd : HasDerivAt (fun s : ℝ ↦ (ξ 0 + s) * (ξ 1 + (x 1 : ℝ) ^ (ξ 2))⁻¹ + ξ 3)
          (1 * (ξ 1 + (x 1 : ℝ) ^ (ξ 2))⁻¹ + 0) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_add (ξ 0)).mul_const _).add (hasDerivAt_const 0 _)
      rw [heq, hd.deriv, one_mul, add_zero, one_div]
    have hpd1 : ∀ x : Fin 2 → ℕ, ∀ ξ : Fin 4 → ℝ, 0 < ξ 1 →
        partialDeriv 1 (hillPropensity x) ξ =
          -ξ 0 / (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) ^ 2 := fun x ξ h1 ↦ by
      rw [partialDeriv_apply]
      have hden_ne : ξ 1 + 0 + (x 1 : ℝ) ^ (ξ 2) ≠ 0 := by
        linarith [Real.rpow_nonneg (Nat.cast_nonneg (x 1)) (ξ 2)]
      have heq : (fun s : ℝ ↦ hillPropensity x (ξ + s • Pi.single 1 (1 : ℝ))) =
          fun s : ℝ ↦ ξ 0 / (ξ 1 + s + (x 1 : ℝ) ^ (ξ 2)) + ξ 3 := by
        ext s; simp [hillPropensity_apply, add_assoc]
      have hden_d : HasDerivAt (fun s : ℝ ↦ ξ 1 + s + (x 1 : ℝ) ^ (ξ 2)) (1 + 0) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add (ξ 1)).add (hasDerivAt_const 0 _)
      have hd := ((hasDerivAt_const (0 : ℝ) (ξ 0)).div hden_d hden_ne).add
        (hasDerivAt_const 0 (ξ 3))
      have hd' : HasDerivAt (fun s : ℝ ↦ ξ 0 / (ξ 1 + s + (x 1 : ℝ) ^ (ξ 2)) + ξ 3) _ 0 := hd
      rw [heq, hd'.deriv]; ring
    refine ⟨fun k x ↦ (contDiffOn_hillPropensity_posOrthant x).mono fun ξ hξ ↦ hpos_mem ξ hξ,
      fun k ↦ ⟨1 / δ, by positivity, 0, le_rfl, fun x ξ hξ ↦ ?_⟩,
      fun k ↦ ⟨(θ 0 + ε) / δ ^ 2, by have := lt_trans hε (hθ 0); positivity, 0, le_rfl,
        fun x ξ hξ ↦ ?_⟩,
      fun k ↦ ⟨1 / δ ^ 2, by positivity, 0, le_rfl, fun x ξ hξ ↦ ?_⟩⟩
    · rw [hillBirthNet_propensity_eq, hpd0 x ξ (hpos_mem ξ hξ 1), Real.rpow_zero]
      have hden : δ ≤ ξ 1 + (x 1 : ℝ) ^ (ξ 2) := by
        linarith [hξ1_lb ξ hξ, Real.rpow_nonneg (Nat.cast_nonneg (x 1)) (ξ 2)]
      rw [abs_of_pos (one_div_pos.mpr (lt_of_lt_of_le hδ hden))]
      linarith [one_div_le_one_div_of_le hδ hden, one_div_nonneg.mpr hδ.le]
    · rw [hillBirthNet_propensity_eq, hpd1 x ξ (hpos_mem ξ hξ 1), Real.rpow_zero]
      have hden : δ ≤ ξ 1 + (x 1 : ℝ) ^ (ξ 2) := by
        linarith [hξ1_lb ξ hξ, Real.rpow_nonneg (Nat.cast_nonneg (x 1)) (ξ 2)]
      rw [abs_div, abs_neg, abs_of_pos (hpos_mem ξ hξ 0),
        abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le hδ hden))]
      have hsq : δ ^ 2 ≤ (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) ^ 2 := pow_le_pow_left₀ hδ.le hden 2
      have hle : ξ 0 / (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) ^ 2 ≤ (θ 0 + ε) / δ ^ 2 :=
        div_le_div₀ (by linarith [hθ 0]) (hξ_ub ξ hξ 0) (sq_pos_of_pos hδ) hsq
      linarith [div_nonneg (by linarith [hθ 0] : 0 ≤ θ 0 + ε) (sq_nonneg δ)]
    · rw [hillBirthNet_propensity_eq, partialDeriv2_apply, partialDeriv_apply, Real.rpow_zero]
      have hev : (fun s : ℝ ↦ partialDeriv 1 (hillPropensity x)
          (ξ + s • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ))) =
          fun s : ℝ ↦ -(ξ 0 + s) * ((ξ 1 + (x 1 : ℝ) ^ (ξ 2)) ^ 2)⁻¹ := by
        ext s
        have h1 : 0 < (ξ + s • (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ)) 1 := by
          simp [hpos_mem ξ hξ 1]
        rw [hpd1 x _ h1]; simp [div_eq_mul_inv]
      have hd : HasDerivAt
          (fun s : ℝ ↦ -(ξ 0 + s) * ((ξ 1 + (x 1 : ℝ) ^ (ξ 2)) ^ 2)⁻¹)
          ((-1) * ((ξ 1 + (x 1 : ℝ) ^ (ξ 2)) ^ 2)⁻¹) 0 :=
        (((hasDerivAt_id' (0 : ℝ)).const_add (ξ 0)).neg).mul_const _
      rw [hev, hd.deriv]
      have hden : δ ≤ ξ 1 + (x 1 : ℝ) ^ (ξ 2) := by
        linarith [hξ1_lb ξ hξ, Real.rpow_nonneg (Nat.cast_nonneg (x 1)) (ξ 2)]
      have hsq : δ ^ 2 ≤ (ξ 1 + (x 1 : ℝ) ^ (ξ 2)) ^ 2 := pow_le_pow_left₀ hδ.le hden 2
      rw [neg_one_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (lt_of_lt_of_le hδ hden))),
        ← one_div]
      linarith [one_div_le_one_div_of_le (sq_pos_of_pos hδ) hsq,
        one_div_nonneg.mpr (sq_nonneg δ)]

end Papers.arxiv_2410_11471
