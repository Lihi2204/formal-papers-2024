module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Evans, Gun Ho Jang, "Relative
   belief inferences from decision theory", arXiv:2406.08732v1, https://arxiv.org/abs/2406.08732.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08732.DiscreteEstimation
public import Papers.arxiv_2406_08732.Discretization

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.LiminfLimsup

/-!
# Relative Belief Credible Regions and Optimality Properties

Formalization of Section 5 (Theorems 8–9 and Section 5 optimality properties) of
`arXiv:2406.08732v1`, proved under standard Lean axioms. (Continuous-space convergence Theorems
10–11 and the conjugate Gaussian location joint non-vacuity benchmark are in
`Papers.arxiv_2406_08732.CredibleConvergence`.)

## Main declarations

- **Section 5 strict-quantile threshold disproof**:
  `not_bddBelow_printed_strictQuantileSet`,
  `exists_printed_strictQuantile_ne_plausibleRegion`.
- **Finite space (`Theorem 8`)**: `lowestPosteriorLossRegion_rbLoss_eq_rbCredibleRegion`.
- **Countable space (`Theorem 9`)**: `rbTruncThreshold`, `rbTruncRegion`,
  `lowestPosteriorLossRegion_rbTruncLoss_eq`, `rbCredibleRegion_subset_liminf_lowestPosteriorLoss`,
  `limsup_lowestPosteriorLoss_subset_rbCredibleRegion`.
- **Section 5 optimality properties**: `rbCredibleThreshold_pos`,
  `measureReal_prior_rbCredibleRegion_le`, `measureReal_prior_rbCredibleRegion_le_posterior`,
  `falseCoverageProb`, `falseCoverageProb_eq_double_integral`,
  `falseCoverageProb_marginal_eq_double_integral`, `falseCoverageProb_rbCredibleRegion_le`,
  `falseCoverageProb_rbCredibleRegion_le_of_credible`,
  `measureReal_posterior_le_rbCredibleRegion`, `setRelativeBeliefRatio_le_rbCredibleRegion`,
  `setRelativeBeliefRatio_le_rbCredibleRegion_of_prior_le`,
  `setRelativeBeliefRatio_le_rbCredibleRegion_of_eq_posterior`, `bayesFactor`,
  `bayesFactor_le_rbCredibleRegion`, `exists_printed_bayesFactor_gt_rbCredibleRegion`.

## Source correspondence

Corresponds to Section 5 (lines 956–1022, 1057–1080) and the Appendix (lines 1213–1231) of
`arXiv:2406.08732v1`:
- Lines 956–975: opening strict-quantile threshold discussion
  (`not_bddBelow_printed_strictQuantileSet`, `exists_printed_strictQuantile_ne_plausibleRegion`;
  repaired strict-quantile properties in `Papers.arxiv_2406_08732.RelativeBelief`).
- Lines 980–995: Theorem 8 (`lowestPosteriorLossRegion_rbLoss_eq_rbCredibleRegion`).
- Lines 997–1022, 1213–1231: characterization of $D_{\eta,\gamma}(x)$ and Theorem 9
  (`lowestPosteriorLossRegion_rbTruncLoss_eq`, `rbCredibleRegion_subset_liminf_lowestPosteriorLoss`,
  `limsup_lowestPosteriorLoss_subset_rbCredibleRegion`).
- Lines 1057–1077: prior-size minimization (`measureReal_prior_rbCredibleRegion_le`),
  false-value coverage representation, unbiasedness, and optimality
  (`falseCoverageProb_eq_double_integral`, `falseCoverageProb_rbCredibleRegion_le`,
  `falseCoverageProb_rbCredibleRegion_le_of_credible`), maximization of set relative belief
  ratios (`setRelativeBeliefRatio_le_rbCredibleRegion`,
  `setRelativeBeliefRatio_le_rbCredibleRegion_of_prior_le`,
  `setRelativeBeliefRatio_le_rbCredibleRegion_of_eq_posterior`), and maximization of Bayes factors
  (`bayesFactor_le_rbCredibleRegion`, `exists_printed_bayesFactor_gt_rbCredibleRegion`).

## Formalization Notes

1. **Strict-quantile inequality (`arXiv:2406.08732v1`, lines 962–963)**: the threshold for
   $C_{\Psi,\gamma}(x) = \{\psi : RB_\Psi(\psi \mid x) > c_\gamma(x)\}$ is printed with
   $\le 1 - \gamma$. Because $RB_\Psi \ge 0$, every $c < 0$ satisfies $\Pi_\Psi(RB_\Psi \le c \mid
   x) = 0 \le 1 - \gamma$ for $\gamma < 1$ (`not_bddBelow_printed_strictQuantileSet`), and even
   restricting $c \ge 0$ gives infimum $0$ and fails to recover $Pl_\Psi(x)$
   (`exists_printed_strictQuantile_ne_plausibleRegion`). Replacing $\le 1 - \gamma$ with
   $\ge 1 - \gamma$ (`rbStrictThreshold` in `RelativeBelief.lean`) restores the stated identities.
2. **Bayes factor comparison condition (`arXiv:2406.08732v1`, line 1076)**: lines 1072–1076 state
   that $C_{\Psi,\gamma}(x)$ maximizes both $RB_\Psi(B \mid x)$ and the Bayes factor among regions
   $B$ with $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$ (with `| x` on the right-hand
   side). While $RB_\Psi(B \mid x) \le RB_\Psi(C_{\Psi,\gamma}(x) \mid x)$ holds for all $B$ with
   $\Pi_\Psi(B) \ge \Pi_\Psi(C_{\Psi,\gamma}(x))$ and hence also under $\Pi_\Psi(B) =
   \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$ (`setRelativeBeliefRatio_le_rbCredibleRegion_of_prior_le`,
   `setRelativeBeliefRatio_le_rbCredibleRegion_of_eq_posterior`), Bayes factor maximization does
   not hold under $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$
   (`exists_printed_bayesFactor_gt_rbCredibleRegion`), and holds under the Evans–Shakhatreh (2008)
   equal-prior-size condition $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x))$
   (`bayesFactor_le_rbCredibleRegion`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology symmDiff

namespace Papers.arxiv_2406_08732

/-! ### Helper for Probability Measures on Countable Spaces -/

section CountableProbHelper

/-- A nonnegative mass function summing to $1$ on a countable space induces a probability measure
with respect to counting measure. -/
lemma isProbabilityMeasure_count_of_tsum_eq_one {E : Type*} [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {πPost : E → ℝ}
    (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hnorm : ∑' ψ : E, πPost ψ = 1) :
    IsProbabilityMeasure (densityMeasure Measure.count πPost) := by
  have hsum : Summable πPost := by
    by_contra hns
    have h0 : ∑' ψ : E, πPost ψ = 0 := tsum_eq_zero_of_not_summable hns
    linarith
  refine ⟨?_⟩
  rw [densityMeasure_apply Measure.count πPost MeasurableSet.univ, setLIntegral_univ,
    lintegral_countable']
  have h_enn : ∑' ψ : E, ENNReal.ofReal (πPost ψ) * Measure.count {ψ} =
      ENNReal.ofReal (∑' ψ : E, πPost ψ) := by
    simp_rw [Measure.count_singleton, mul_one]
    exact (ENNReal.ofReal_tsum_of_nonneg hπPost hsum).symm
  rw [h_enn, hnorm, ENNReal.ofReal_one]

private lemma summable_of_tsum_eq_one_cred {E : Type*} {f : E → ℝ}
    (hf : ∑' ψ : E, f ψ = 1) : Summable f := by
  by_contra hns
  have h0 : ∑' ψ : E, f ψ = 0 := tsum_eq_zero_of_not_summable hns
  linarith

end CountableProbHelper

/-! ### Section 5 Opening: Printed Strict-Quantile Inequality Counterexample -/

section StrictQuantileCounterexample

/-- For any nonnegative prior and posterior densities and any $\gamma < 1$, the printed threshold
set $\{c \in \mathbb{R} : \Pi_\Psi(RB_\Psi(\psi \mid x) \le c \mid x) \le 1 - \gamma\}$ contains
every $c < 0$ and is therefore not bounded below in $\mathbb{R}$. -/
theorem not_bddBelow_printed_strictQuantileSet {E : Type*} [MeasurableSpace E] (νΨ : Measure E)
    {πΨ πPost : E → ℝ} (hπΨ : ∀ ψ, 0 ≤ πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) {γ : ℝ} (hγ : γ < 1) :
    ¬ BddBelow {c : ℝ |
      (densityMeasure νΨ πPost).real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ c} ≤ 1 - γ} := by
  rintro ⟨m, hm⟩
  let c : ℝ := min m 0 - 1
  have hc_neg : c < 0 := by
    have hle : min m 0 ≤ 0 := min_le_right m 0
    linarith
  have hempty : {ψ : E | relativeBeliefRatio πΨ πPost ψ ≤ c} = ∅ := by
    ext ψ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hc_neg (relativeBeliefRatio_nonneg (hπΨ ψ) (hπPost ψ))
  have hc_mem : c ∈ {c : ℝ |
      (densityMeasure νΨ πPost).real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ c} ≤ 1 - γ} := by
    change (densityMeasure νΨ πPost).real {ψ | relativeBeliefRatio πΨ πPost ψ ≤ c} ≤ 1 - γ
    rw [hempty, measureReal_empty]
    linarith
  have hle_m : min m 0 ≤ m := min_le_left m 0
  linarith [hm hc_mem]

/-- Concrete strictly positive binary Bayesian model (`Bool` with counting measure) disproving the
printed $\le 1 - \gamma$ strict-quantile formula even when thresholds are restricted to $c \ge 0$:
at $\gamma = \Pi_\Psi(Pl_\Psi(x) \mid x) = 3/4 \in (0, 1)$, the nonnegative printed threshold set is
nonempty and bounded below with infimum $0$, yielding $\{\psi : RB_\Psi(\psi \mid x) > 0\} =
\mathrm{univ} \ne Pl_\Psi(x)$. -/
theorem exists_printed_strictQuantile_ne_plausibleRegion :
    ∃ (πΨ : Bool → ℝ) (f : Bool → Bool → ℝ),
      (∀ θ, 0 < πΨ θ) ∧ (∑ θ : Bool, πΨ θ = 1) ∧
      (∀ θ x, 0 < f θ x) ∧ (∀ θ, ∑ x : Bool, f θ x = 1) ∧
      let πPost : Bool → ℝ := fun θ ↦ posteriorDensity Measure.count πΨ f θ true
      let γ : ℝ := (densityMeasure Measure.count πPost).real (plausibleRegion πΨ πPost)
      let S : Set ℝ := {c : ℝ | 0 ≤ c ∧
        (densityMeasure Measure.count πPost).real {θ | relativeBeliefRatio πΨ πPost θ ≤ c} ≤ 1 - γ}
      γ ∈ Set.Ioo 0 1 ∧ S.Nonempty ∧ BddBelow S ∧ sInf S = 0 ∧
        {θ : Bool | sInf S < relativeBeliefRatio πΨ πPost θ} ≠ plausibleRegion πΨ πPost := by
  let πΨ : Bool → ℝ := fun _ ↦ 1 / 2
  let f : Bool → Bool → ℝ := fun θ x ↦ if θ = x then 3 / 4 else 1 / 4
  refine ⟨πΨ, f, fun _ ↦ by norm_num [πΨ], by norm_num [πΨ, Fintype.sum_bool],
    fun θ x ↦ by dsimp only [f]; split_ifs <;> norm_num,
    fun θ ↦ by cases θ <;> norm_num [f, Fintype.sum_bool], ?_⟩
  intro πPost γ S
  have hm_true : priorPredictiveDensity Measure.count πΨ f true = 1 / 2 := by
    rw [priorPredictiveDensity_apply, integral_fintype Integrable.of_finite]
    simp only [πΨ, f, Fintype.sum_bool, Measure.real, Measure.count_singleton,
      ENNReal.toReal_one, one_smul, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hpost_true : πPost true = 3 / 4 := by
    simp only [πPost, posteriorDensity_apply, hm_true, πΨ, f, ↓reduceIte]
    norm_num
  have hpost_false : πPost false = 1 / 4 := by
    simp only [πPost, posteriorDensity_apply, hm_true, πΨ, f, Bool.false_eq_true, ↓reduceIte]
    norm_num
  have hrb_true : relativeBeliefRatio πΨ πPost true = 3 / 2 := by
    rw [relativeBeliefRatio_apply, hpost_true]
    norm_num [πΨ]
  have hrb_false : relativeBeliefRatio πΨ πPost false = 1 / 2 := by
    rw [relativeBeliefRatio_apply, hpost_false]
    norm_num [πΨ]
  have hpl_eq : plausibleRegion πΨ πPost = {true} := by
    ext b
    cases b
    · simp only [mem_plausibleRegion_iff, hrb_false, Set.mem_singleton_iff, Bool.false_eq_true,
        iff_false, not_lt]
      norm_num
    · simp only [mem_plausibleRegion_iff, hrb_true, Set.mem_singleton_iff, iff_true]
      norm_num
  have hγ_eq : γ = 3 / 4 := by
    change (densityMeasure Measure.count πPost).real (plausibleRegion πΨ πPost) = 3 / 4
    rw [hpl_eq, measureReal_def, densityMeasure_apply _ _ (MeasurableSet.singleton true),
      lintegral_singleton, Measure.count_singleton, mul_one, hpost_true,
      ENNReal.toReal_ofReal (by norm_num)]
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨le_rfl, ?_⟩
    have hemp : {θ : Bool | relativeBeliefRatio πΨ πPost θ ≤ 0} = ∅ := by
      ext b
      cases b <;> simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
        hrb_true, hrb_false] <;> norm_num
    rw [hemp, measureReal_empty, hγ_eq]
    norm_num
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hc ↦ hc.1⟩
  have hsInf : sInf S = 0 :=
    le_antisymm (csInf_le hS_bdd h0_mem) (le_csInf hS_ne fun _ hc ↦ hc.1)
  refine ⟨by rw [hγ_eq]; constructor <;> norm_num, hS_ne, hS_bdd, hsInf, ?_⟩
  intro heq
  have hfalse_mem : false ∈ {θ : Bool | sInf S < relativeBeliefRatio πΨ πPost θ} := by
    simp only [Set.mem_ofPred_eq, hsInf, hrb_false]
    norm_num
  rw [heq, hpl_eq] at hfalse_mem
  exact Bool.false_ne_true hfalse_mem

end StrictQuantileCounterexample

/-! ### Section 5, Theorem 8: Finite Parameter Spaces -/

section FiniteTheorem8

variable {E : Type*} [MeasurableSpace E]

private lemma finite_sInf_sub_eq_sub_sSup {S : ℝ} {f : E → ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) (hf_nn : ∀ ψ, 0 ≤ f ψ)
    (hf_meas : Measurable f) :
    sInf {k : ℝ | γ ≤ μ.real {ψ | S - f ψ ≤ k}} = S - sSup {c : ℝ | γ ≤ μ.real {ψ | c ≤ f ψ}} := by
  let A : Set ℝ := {c : ℝ | γ ≤ μ.real {ψ | c ≤ f ψ}}
  let B : Set ℝ := {k : ℝ | γ ≤ μ.real {ψ | S - f ψ ≤ k}}
  have hA_ne : A.Nonempty := by
    refine ⟨0, ?_⟩
    have huniv : {ψ : E | 0 ≤ f ψ} = Set.univ := Set.eq_univ_of_forall hf_nn
    change γ ≤ μ.real {ψ | 0 ≤ f ψ}
    rw [huniv, probReal_univ]
    exact hγ.2
  have hA_bdd : BddAbove A := upperThresholdSet_bddAbove hf_meas hγ.1
  have hB_eq : B = (fun c ↦ S - c) '' A := by
    ext k
    simp only [B, A, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hk
      refine ⟨S - k, ?_, by ring⟩
      have hset : {ψ : E | S - k ≤ f ψ} = {ψ : E | S - f ψ ≤ k} := by
        ext ψ; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rwa [hset]
    · rintro ⟨c, hc, rfl⟩
      have hset : {ψ : E | S - f ψ ≤ S - c} = {ψ : E | c ≤ f ψ} := by
        ext ψ; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rwa [hset]
  have hB_ne : B.Nonempty := hB_eq ▸ hA_ne.image _
  have hB_bdd : BddBelow B := by
    rcases hA_bdd with ⟨M, hM⟩
    refine ⟨S - M, ?_⟩
    rw [hB_eq]
    rintro k ⟨c, hc, rfl⟩
    linarith [hM hc]
  refine le_antisymm ?_ ?_
  · refine csInf_le hB_bdd ?_
    have hm : S - sSup A ∈ B := by
      rw [hB_eq]
      exact ⟨sSup A, le_measureReal_sSup_superlevel hf_meas hA_ne hA_bdd, rfl⟩
    exact hm
  · refine le_csInf hB_ne ?_
    intro k hk
    change k ∈ B at hk
    rw [hB_eq] at hk
    rcases hk with ⟨c, hc, rfl⟩
    exact sub_le_sub_left (le_csSup hA_bdd hc) S

/-- On a finite parameter space $E$ with counting measure, strictly positive prior density
$\pi_\Psi > 0$, and normalized posterior $\pi_{\mathrm{post}} \ge 0$, the $\gamma$-lowest
posterior loss credible region for `rbLoss id πΨ` equals the relative belief $\gamma$-credible
region `rbCredibleRegion Measure.count πΨ πPost γ` for every $\gamma \in (0, 1]$. -/
theorem lowestPosteriorLossRegion_rbLoss_eq_rbCredibleRegion [Finite E]
    [MeasurableSingletonClass E] {πΨ πPost : E → ℝ}
    (hπΨ : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hnorm : ∑' ψ : E, πPost ψ = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    lowestPosteriorLossRegion (densityMeasure Measure.count πPost) (rbLoss id πΨ) γ =
      rbCredibleRegion Measure.count πΨ πPost γ := by
  have _ : Fintype E := Fintype.ofFinite E
  have hsum_int : ∫ ψ, πPost ψ ∂Measure.count = 1 := by
    rw [integral_countable Integrable.of_finite]
    simpa [measureReal_def, Measure.count_singleton] using hnorm
  have _ : IsProbabilityMeasure (densityMeasure Measure.count πPost) :=
    isProbabilityMeasure_densityMeasure hπPost hsum_int
  set S : ℝ := ∑' ψ : E, relativeBeliefRatio πΨ πPost ψ
  have hrisk : ∀ ψ : E,
      posteriorRisk (densityMeasure Measure.count πPost) (rbLoss id πΨ) ψ =
        S - relativeBeliefRatio πΨ πPost ψ :=
    fun ψ ↦ posteriorRisk_rbLoss_eq_sum hπPost ψ
  have hthresh :
      lowestPosteriorLossThreshold (densityMeasure Measure.count πPost) (rbLoss id πΨ) γ =
        S - rbCredibleThreshold Measure.count πΨ πPost γ := by
    rw [lowestPosteriorLossThreshold_def, rbCredibleThreshold_def]
    simp_rw [hrisk]
    exact finite_sInf_sub_eq_sub_sSup hγ (fun ψ ↦ by
      rw [relativeBeliefRatio_apply]; exact div_nonneg (hπPost ψ) (hπΨ ψ).le)
      Measurable.of_discrete
  ext ψ
  rw [mem_lowestPosteriorLossRegion_iff, mem_rbCredibleRegion_iff, hrisk, hthresh]
  constructor <;> intro h <;> linarith

end FiniteTheorem8

/-! ### Section 5, Theorem 9: Countable Parameter Spaces and Truncated Loss -/

section CountableTheorem9

variable {E : Type*} [MeasurableSpace E]

/-- Threshold $d_{\eta,\gamma}(x) = \sup\{d : \Pi_\Psi(\mathrm{rbTruncScore}\,\eta \ge d \mid x)
\ge \gamma\}$ for the countable truncated relative belief score. -/
noncomputable def rbTruncThreshold (η : ℝ) (πΨ πPost : E → ℝ) (γ : ℝ) : ℝ :=
  sSup {d : ℝ | γ ≤ (densityMeasure Measure.count πPost).real
    {ψ | d ≤ rbTruncScore η πΨ πPost ψ}}

/-- Definitional unfolding of `rbTruncThreshold`. -/
lemma rbTruncThreshold_def (η : ℝ) (πΨ πPost : E → ℝ) (γ : ℝ) :
    rbTruncThreshold η πΨ πPost γ =
      sSup {d : ℝ | γ ≤ (densityMeasure Measure.count πPost).real
        {ψ | d ≤ rbTruncScore η πΨ πPost ψ}} := by rfl

/-- Superlevel region $\{\psi : \mathrm{rbTruncScore}\,\eta\,\pi_\Psi\,\pi_{\mathrm{post}}\,\psi
\ge d_{\eta,\gamma}(x)\}$. -/
noncomputable def rbTruncRegion (η : ℝ) (πΨ πPost : E → ℝ) (γ : ℝ) : Set E :=
  {ψ | rbTruncThreshold η πΨ πPost γ ≤ rbTruncScore η πΨ πPost ψ}

/-- Definitional unfolding of `rbTruncRegion`. -/
lemma rbTruncRegion_def (η : ℝ) (πΨ πPost : E → ℝ) (γ : ℝ) :
    rbTruncRegion η πΨ πPost γ =
      {ψ | rbTruncThreshold η πΨ πPost γ ≤ rbTruncScore η πΨ πPost ψ} := by rfl

/-- Membership characterization for `rbTruncRegion`. -/
@[simp, grind =]
lemma mem_rbTruncRegion_iff {η : ℝ} {πΨ πPost : E → ℝ} {γ : ℝ} {ψ : E} :
    ψ ∈ rbTruncRegion η πΨ πPost γ ↔
      rbTruncThreshold η πΨ πPost γ ≤ rbTruncScore η πΨ πPost ψ := by rfl

private lemma rbTruncThresholdSet_nonempty {η : ℝ} (hη : 0 < η) {πΨ πPost : E → ℝ}
    (hπPost : ∀ ψ, 0 ≤ πPost ψ) [IsProbabilityMeasure (densityMeasure Measure.count πPost)]
    {γ : ℝ} (hγ : γ ≤ 1) :
    {d : ℝ | γ ≤ (densityMeasure Measure.count πPost).real
      {ψ | d ≤ rbTruncScore η πΨ πPost ψ}}.Nonempty := by
  refine ⟨0, ?_⟩
  have huniv : {ψ : E | 0 ≤ rbTruncScore η πΨ πPost ψ} = Set.univ :=
    Set.eq_univ_of_forall fun ψ ↦ rbTruncScore_nonneg hη hπPost ψ
  change γ ≤ (densityMeasure Measure.count πPost).real {ψ | 0 ≤ rbTruncScore η πΨ πPost ψ}
  rw [huniv, probReal_univ]
  exact hγ

private lemma rbTruncThresholdSet_bddAbove [Countable E] [MeasurableSingletonClass E]
    {η : ℝ} {πΨ πPost : E → ℝ} [IsFiniteMeasure (densityMeasure Measure.count πPost)]
    {γ : ℝ} (hγ : 0 < γ) :
    BddAbove {d : ℝ | γ ≤ (densityMeasure Measure.count πPost).real
      {ψ | d ≤ rbTruncScore η πΨ πPost ψ}} :=
  upperThresholdSet_bddAbove Measurable.of_discrete hγ

/-- Characterization of the countable-space $\gamma$-lowest posterior loss region under
`rbTruncLoss η id πΨ`: for $\eta > 0$, probability posterior $\pi_{\mathrm{post}}$, and
$\gamma \in (0, 1]$, `lowestPosteriorLossRegion` equals `rbTruncRegion η πΨ πPost γ`. -/
theorem lowestPosteriorLossRegion_rbTruncLoss_eq [Countable E] [MeasurableSingletonClass E]
    {η : ℝ} (hη : 0 < η) {πΨ πPost : E → ℝ}
    (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hnorm : ∑' ψ : E, πPost ψ = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    lowestPosteriorLossRegion (densityMeasure Measure.count πPost) (rbTruncLoss η id πΨ) γ =
      rbTruncRegion η πΨ πPost γ := by
  have _ : IsProbabilityMeasure (densityMeasure Measure.count πPost) :=
    isProbabilityMeasure_count_of_tsum_eq_one hπPost hnorm
  have hsum_post : Summable πPost := summable_of_tsum_eq_one_cred hnorm
  set S : ℝ := ∑' ψ : E, rbTruncScore η πΨ πPost ψ
  have hrisk : ∀ ψ : E,
      posteriorRisk (densityMeasure Measure.count πPost) (rbTruncLoss η id πΨ) ψ =
        S - rbTruncScore η πΨ πPost ψ :=
    fun ψ ↦ posteriorRisk_rbTruncLoss_eq hη hπPost hsum_post ψ
  let A : Set ℝ := {d : ℝ | γ ≤ (densityMeasure Measure.count πPost).real
    {ψ | d ≤ rbTruncScore η πΨ πPost ψ}}
  let B : Set ℝ := {k : ℝ | γ ≤ (densityMeasure Measure.count πPost).real
    {ψ | S - rbTruncScore η πΨ πPost ψ ≤ k}}
  have hA_ne : A.Nonempty := rbTruncThresholdSet_nonempty hη hπPost hγ.2
  have hA_bdd : BddAbove A := rbTruncThresholdSet_bddAbove hγ.1
  have hB_eq : B = (fun d ↦ S - d) '' A := by
    ext k
    simp only [B, A, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hk
      refine ⟨S - k, ?_, by ring⟩
      have hset : {ψ : E | S - k ≤ rbTruncScore η πΨ πPost ψ} =
          {ψ : E | S - rbTruncScore η πΨ πPost ψ ≤ k} := by
        ext ψ; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rwa [hset]
    · rintro ⟨d, hd, rfl⟩
      have hset : {ψ : E | S - rbTruncScore η πΨ πPost ψ ≤ S - d} =
          {ψ : E | d ≤ rbTruncScore η πΨ πPost ψ} := by
        ext ψ; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      rwa [hset]
  have hB_ne : B.Nonempty := hB_eq ▸ hA_ne.image _
  have hB_bdd : BddBelow B := by
    rcases hA_bdd with ⟨M, hM⟩
    refine ⟨S - M, ?_⟩
    rw [hB_eq]
    rintro k ⟨d, hd, rfl⟩
    linarith [hM hd]
  have hthresh :
      lowestPosteriorLossThreshold (densityMeasure Measure.count πPost) (rbTruncLoss η id πΨ) γ =
        S - rbTruncThreshold η πΨ πPost γ := by
    rw [lowestPosteriorLossThreshold_def, rbTruncThreshold_def]
    simp_rw [hrisk]
    refine le_antisymm ?_ ?_
    · refine csInf_le hB_bdd ?_
      have hm : S - sSup A ∈ B := by
        rw [hB_eq]
        exact ⟨sSup A, le_measureReal_sSup_superlevel Measurable.of_discrete hA_ne hA_bdd, rfl⟩
      exact hm
    · refine le_csInf hB_ne ?_
      intro k hk
      change k ∈ B at hk
      rw [hB_eq] at hk
      rcases hk with ⟨d, hd, rfl⟩
      exact sub_le_sub_left (le_csSup hA_bdd hd) S
  ext ψ
  rw [mem_lowestPosteriorLossRegion_iff, mem_rbTruncRegion_iff, hrisk, hthresh]
  constructor <;> intro h <;> linarith

/-- Monotonicity of `rbTruncThreshold` and upper bound by `rbCredibleThreshold` for $\eta > 0$
and $\gamma \in (0, 1]$. -/
lemma rbTruncThreshold_le_rbCredibleThreshold [Countable E] [MeasurableSingletonClass E]
    {η : ℝ} (hη : 0 < η) {πΨ πPost : E → ℝ}
    (hπΨ : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hnorm : ∑' ψ : E, πPost ψ = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    rbTruncThreshold η πΨ πPost γ ≤ rbCredibleThreshold Measure.count πΨ πPost γ := by
  have _ : IsProbabilityMeasure (densityMeasure Measure.count πPost) :=
    isProbabilityMeasure_count_of_tsum_eq_one hπPost hnorm
  refine csSup_le (rbTruncThresholdSet_nonempty hη hπPost hγ.2) fun d hd ↦ ?_
  have hsub : {ψ : E | d ≤ rbTruncScore η πΨ πPost ψ} ⊆
      {ψ : E | d ≤ relativeBeliefRatio πΨ πPost ψ} :=
    fun ψ hψ ↦ le_trans hψ (rbTruncScore_le_relativeBeliefRatio hπΨ hπPost ψ)
  have hbdd := rbCredibleThresholdSet_bddAbove (νΨ := Measure.count) (πΨ := πΨ) (πPost := πPost)
    Measurable.of_discrete Measurable.of_discrete hγ.1
  rw [rbCredibleThreshold_def]
  exact le_csSup hbdd (le_trans hd (measureReal_mono hsub))

/-- First inclusion of the countable limiting theorem: for every $\gamma \in (0, 1]$,
$C_{\Psi,\gamma}(x) \subseteq \liminf_{\eta \to 0^+} D_{\eta,\gamma}(x)$. -/
theorem rbCredibleRegion_subset_liminf_lowestPosteriorLoss [Countable E]
    [MeasurableSingletonClass E] {πΨ πPost : E → ℝ}
    (hπΨ : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hnorm : ∑' ψ : E, πPost ψ = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    rbCredibleRegion Measure.count πΨ πPost γ ⊆
      Filter.liminf (fun η ↦ lowestPosteriorLossRegion (densityMeasure Measure.count πPost)
        (rbTruncLoss η id πΨ) γ) (𝓝[>] (0 : ℝ)) := by
  intro ψ hψ
  rw [mem_rbCredibleRegion_iff] at hψ
  rw [Filter.mem_liminf_iff_eventually_mem]
  filter_upwards [Ioc_mem_nhdsGT (hπΨ ψ)] with η ⟨hη_pos, hη_le⟩
  rw [lowestPosteriorLossRegion_rbTruncLoss_eq hη_pos hπPost hnorm hγ, mem_rbTruncRegion_iff,
    rbTruncScore_eq_relativeBeliefRatio hη_le]
  exact le_trans (rbTruncThreshold_le_rbCredibleThreshold hη_pos hπΨ hπPost hnorm hγ) hψ

/-- Second inclusion of the countable limiting theorem: for every $\gamma \in (0, 1]$ and
$\gamma' \in (\gamma, 1]$,
$\limsup_{\eta \to 0^+} D_{\eta,\gamma}(x) \subseteq C_{\Psi,\gamma'}(x)$. -/
theorem limsup_lowestPosteriorLoss_subset_rbCredibleRegion [Countable E]
    [MeasurableSingletonClass E] {πΨ πPost : E → ℝ}
    (hπΨ : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hnorm : ∑' ψ : E, πPost ψ = 1)
    {γ γ' : ℝ} (hγ : γ ∈ Set.Ioc 0 1) (hγ' : γ' ∈ Set.Ioc γ 1) :
    Filter.limsup (fun η ↦ lowestPosteriorLossRegion (densityMeasure Measure.count πPost)
        (rbTruncLoss η id πΨ) γ) (𝓝[>] (0 : ℝ)) ⊆
      rbCredibleRegion Measure.count πΨ πPost γ' := by
  have _ : IsProbabilityMeasure (densityMeasure Measure.count πPost) :=
    isProbabilityMeasure_count_of_tsum_eq_one hπPost hnorm
  set μPost := densityMeasure Measure.count πPost
  set c := rbCredibleThreshold Measure.count πΨ πPost γ'
  have hγ'_mem : γ' ∈ Set.Ioc 0 1 := ⟨lt_trans hγ.1 hγ'.1, hγ'.2⟩
  have hcov : γ' ≤ μPost.real (rbCredibleRegion Measure.count πΨ πPost γ') :=
    le_measureReal_rbCredibleRegion Measurable.of_discrete Measurable.of_discrete
      (fun ψ ↦ (hπΨ ψ).le) hπPost hγ'_mem
  have hcov_eq : rbCredibleRegion Measure.count πΨ πPost γ' =
      {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ} := by
    ext ψ; rw [mem_rbCredibleRegion_iff]; rfl
  have hcov_gt : γ < μPost.real {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ} := by
    rw [← hcov_eq]
    exact lt_of_lt_of_le hγ'.1 hcov
  let S : ℕ → Set E := fun n ↦ {ψ | c ≤ rbTruncScore (1 / ((n : ℝ) + 1)) πΨ πPost ψ}
  have hS_mono : Monotone S := by
    intro m n hmn ψ hψ
    change c ≤ rbTruncScore (1 / ((n : ℝ) + 1)) πΨ πPost ψ
    refine le_trans hψ ?_
    rw [rbTruncScore_apply, rbTruncScore_apply]
    refine div_le_div_of_nonneg_left (hπPost ψ)
      (lt_of_lt_of_le (by positivity) (le_max_left _ _)) (max_le_max ?_ le_rfl)
    have hle_cast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      linarith
    exact one_div_le_one_div_of_le (by positivity) hle_cast
  have hS_union : (⋃ n, S n) = {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ} := by
    ext ψ
    simp only [mem_iUnion, mem_ofPred_eq, S]
    constructor
    · rintro ⟨n, hn⟩
      exact le_trans hn (rbTruncScore_le_relativeBeliefRatio hπΨ hπPost ψ)
    · intro hψ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (hπΨ ψ)
      refine ⟨N, ?_⟩
      rw [rbTruncScore_eq_relativeBeliefRatio hN.le]
      exact hψ
  have htend_enn := tendsto_measure_iUnion_atTop (μ := μPost) hS_mono
  rw [hS_union] at htend_enn
  have htend_real : Tendsto (fun n ↦ μPost.real (S n)) atTop
      (𝓝 (μPost.real {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ})) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μPost _)).comp htend_enn
  obtain ⟨N, hN⟩ := (htend_real.eventually (lt_mem_nhds hcov_gt)).exists
  have hbound_N : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  have h_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      lowestPosteriorLossRegion μPost (rbTruncLoss η id πΨ) γ ⊆
        rbCredibleRegion Measure.count πΨ πPost γ' := by
    filter_upwards [Ioo_mem_nhdsGT hbound_N] with η ⟨hη_pos, hη_lt⟩
    rw [lowestPosteriorLossRegion_rbTruncLoss_eq hη_pos hπPost hnorm hγ]
    have hsub_SN : S N ⊆ {ψ | c ≤ rbTruncScore η πΨ πPost ψ} := by
      intro ψ hψ
      change c ≤ rbTruncScore η πΨ πPost ψ
      refine le_trans hψ ?_
      rw [rbTruncScore_apply, rbTruncScore_apply]
      exact div_le_div_of_nonneg_left (hπPost ψ)
        (lt_of_lt_of_le hη_pos (le_max_left _ _)) (max_le_max hη_lt.le le_rfl)
    have hc_le_d : c ≤ rbTruncThreshold η πΨ πPost γ := by
      refine le_csSup (rbTruncThresholdSet_bddAbove hγ.1) ?_
      exact le_trans hN.le (measureReal_mono hsub_SN)
    intro ψ hψ
    rw [mem_rbTruncRegion_iff] at hψ
    rw [mem_rbCredibleRegion_iff]
    exact le_trans (le_trans hc_le_d hψ) (rbTruncScore_le_relativeBeliefRatio hπΨ hπPost ψ)
  intro ψ hψ
  rw [Filter.mem_limsup_iff_frequently_mem] at hψ
  exact (hψ.and_eventually h_ev).exists.elim fun η ⟨hmem, hsub⟩ ↦ hsub hmem

end CountableTheorem9

/-! ### Section 5: Optimality Properties of Relative Belief Credible Regions -/

section OptimalityProperties

variable {E : Type*} [MeasurableSpace E]

private lemma measurableSet_rbCredibleRegion {νΨ : Measure E} {πΨ πPost : E → ℝ} {γ : ℝ}
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost) :
    MeasurableSet (rbCredibleRegion νΨ πΨ πPost γ) := by
  have heq : rbCredibleRegion νΨ πΨ πPost γ =
      {ψ | rbCredibleThreshold νΨ πΨ πPost γ ≤ πPost ψ / πΨ ψ} := by
    ext ψ; rw [mem_rbCredibleRegion_iff, relativeBeliefRatio_apply]; rfl
  rw [heq]
  exact measurableSet_le measurable_const (hπPost_meas.div hπΨ_meas)

private lemma mul_prior_le_posterior_of_mem_rbCredibleRegion {νΨ : Measure E} {πΨ πPost : E → ℝ}
    {γ : ℝ} {c : ℝ} (hc_eq : c = rbCredibleThreshold νΨ πΨ πPost γ)
    (hπΨ : ∀ ψ, 0 ≤ πΨ ψ)
    [IsFiniteMeasure (densityMeasure νΨ πPost)]
    {S : Set E} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ rbCredibleRegion νΨ πΨ πPost γ) :
    c * (densityMeasure νΨ πΨ).real S ≤ (densityMeasure νΨ πPost).real S := by
  by_cases hc : c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc measureReal_nonneg).trans measureReal_nonneg
  · push Not at hc
    have h_enn : ENNReal.ofReal c * densityMeasure νΨ πΨ S ≤ densityMeasure νΨ πPost S := by
      rw [densityMeasure_apply νΨ πΨ hS_meas, densityMeasure_apply νΨ πPost hS_meas,
        ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hS_meas fun ψ hψ ↦ ?_
      rw [← ENNReal.ofReal_mul hc.le]
      apply ENNReal.ofReal_le_ofReal
      have hmem := hS_sub hψ
      rw [mem_rbCredibleRegion_iff, ← hc_eq, relativeBeliefRatio_apply] at hmem
      by_cases h0 : πΨ ψ = 0
      · have hc_zero : c ≤ 0 := by rwa [h0, div_zero] at hmem
        exact absurd hc_zero hc.not_ge
      · have hpos : 0 < πΨ ψ := lt_of_le_of_ne (hπΨ ψ) (Ne.symm h0)
        exact (le_div_iff₀ hpos).mp hmem
    have htr := ENNReal.toReal_mono (measure_ne_top _ _) h_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← measureReal_def,
      ← measureReal_def] at htr

private lemma posterior_le_mul_prior_of_not_mem_rbCredibleRegion {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} {c : ℝ} (hc_eq : c = rbCredibleThreshold νΨ πΨ πPost γ)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    [IsFiniteMeasure (densityMeasure νΨ πΨ)]
    {S : Set E} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ (rbCredibleRegion νΨ πΨ πPost γ)ᶜ) :
    (densityMeasure νΨ πPost).real S ≤ c * (densityMeasure νΨ πΨ).real S := by
  by_cases hc : c ≤ 0
  · have h_zero : densityMeasure νΨ πPost S = 0 := by
      rw [densityMeasure_apply νΨ πPost hS_meas]
      refine setLIntegral_eq_zero hS_meas fun ψ hψ ↦ ?_
      have hn := hS_sub hψ
      rw [Set.mem_compl_iff, mem_rbCredibleRegion_iff, ← hc_eq, not_le,
        relativeBeliefRatio_apply] at hn
      have hneg : πPost ψ / πΨ ψ < 0 := lt_of_lt_of_le hn hc
      have hpos : 0 ≤ πPost ψ / πΨ ψ := div_nonneg (hπPost ψ) (hπΨ_pos ψ).le
      exact absurd hneg (not_lt_of_ge hpos)
    rw [measureReal_def, h_zero, ENNReal.toReal_zero]
    by_cases hS_empty : S = ∅
    · subst hS_empty; simp
    · obtain ⟨ψ, hψ⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
      have hn := hS_sub hψ
      rw [Set.mem_compl_iff, mem_rbCredibleRegion_iff, ← hc_eq, not_le,
        relativeBeliefRatio_apply] at hn
      have hpos : 0 ≤ πPost ψ / πΨ ψ := div_nonneg (hπPost ψ) (hπΨ_pos ψ).le
      exact absurd (lt_of_lt_of_le hn hc) (not_lt_of_ge hpos)
  · push Not at hc
    have h_enn : densityMeasure νΨ πPost S ≤ ENNReal.ofReal c * densityMeasure νΨ πΨ S := by
      rw [densityMeasure_apply νΨ πPost hS_meas, densityMeasure_apply νΨ πΨ hS_meas,
        ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' hS_meas fun ψ hψ ↦ ?_
      rw [← ENNReal.ofReal_mul hc.le]
      apply ENNReal.ofReal_le_ofReal
      have hn := hS_sub hψ
      rw [Set.mem_compl_iff, mem_rbCredibleRegion_iff, ← hc_eq, not_le,
        relativeBeliefRatio_apply] at hn
      exact (div_le_iff₀ (hπΨ_pos ψ)).mp (le_of_lt hn)
    have hfin : ENNReal.ofReal c * densityMeasure νΨ πΨ S ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have htr := ENNReal.toReal_mono hfin h_enn
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← measureReal_def,
      ← measureReal_def] at htr

/-- Positivity of `rbCredibleThreshold` for $\gamma \in (0, 1)$ when $\pi_\Psi > 0$ and the
posterior induces a probability measure. -/
theorem rbCredibleThreshold_pos {νΨ : Measure E} {πΨ πPost : E → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hγ : γ ∈ Set.Ioo 0 1) :
    0 < rbCredibleThreshold νΨ πΨ πPost γ := by
  let μPost := densityMeasure νΨ πPost
  have hzero_le : μPost {ψ | πPost ψ ≤ 0} = 0 := by
    rw [densityMeasure_apply νΨ πPost (measurableSet_le hπPost_meas measurable_const)]
    exact setLIntegral_eq_zero (measurableSet_le hπPost_meas measurable_const) fun ψ hψ ↦
      ENNReal.ofReal_eq_zero.mpr hψ
  have hpos_eq : {ψ : E | 0 < relativeBeliefRatio πΨ πPost ψ} = {ψ : E | πPost ψ ≤ 0}ᶜ := by
    ext ψ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, relativeBeliefRatio_apply]
    exact ⟨fun h ↦ by
      by_contra! hle; exact h.not_ge (div_nonpos_of_nonpos_of_nonneg hle (hπΨ_pos ψ).le),
      fun h ↦ div_pos h (hπΨ_pos ψ)⟩
  have hpos_prob : μPost.real {ψ | 0 < relativeBeliefRatio πΨ πPost ψ} = 1 := by
    have hsum := measureReal_add_measureReal_compl (μ := μPost)
      (measurableSet_le hπPost_meas (measurable_const (a := (0 : ℝ))))
    rw [probReal_univ, ← hpos_eq, measureReal_def, hzero_le, ENNReal.toReal_zero,
      zero_add] at hsum
    exact hsum
  let S : ℕ → Set E := fun n ↦ {ψ | 1 / ((n : ℝ) + 1) ≤ relativeBeliefRatio πΨ πPost ψ}
  have hS_mono : Monotone S :=
    fun m n hmn ψ (hψ : 1 / ((m : ℝ) + 1) ≤ relativeBeliefRatio πΨ πPost ψ) ↦
      le_trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1)) hψ
  have hS_iUnion : (⋃ n, S n) = {ψ | 0 < relativeBeliefRatio πΨ πPost ψ} := by
    ext ψ; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn, fun hpos ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos; exact ⟨n, hn.le⟩
  have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μPost) hS_mono
  rw [hS_iUnion] at htend
  have htend_real : Tendsto (fun n ↦ μPost.real (S n)) atTop
      (𝓝 (μPost.real {ψ | 0 < relativeBeliefRatio πΨ πPost ψ})) := by
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μPost _)).comp htend
  rw [hpos_prob] at htend_real
  obtain ⟨N, hN⟩ := (htend_real.eventually (lt_mem_nhds hγ.2)).exists
  have hN_mem : 1 / ((N : ℝ) + 1) ∈
      {c : ℝ | γ ≤ μPost.real {ψ | c ≤ relativeBeliefRatio πΨ πPost ψ}} := le_of_lt hN
  have h1pos : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  rw [rbCredibleThreshold_def]
  exact h1pos.trans_le (le_csSup (rbCredibleThresholdSet_bddAbove hπΨ_meas hπPost_meas hγ.1) hN_mem)

private lemma measureReal_prior_rbCredibleRegion_le_of_pos {νΨ : Measure E} {πΨ πPost : E → ℝ}
    {γ : ℝ} [IsFiniteMeasure (densityMeasure νΨ πΨ)] [IsFiniteMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (hthresh : 0 < rbCredibleThreshold νΨ πΨ πPost γ)
    (hexact : (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) = γ)
    {B : Set E} (hB_meas : MeasurableSet B)
    (hB_cov : γ ≤ (densityMeasure νΨ πPost).real B) :
    (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) ≤
      (densityMeasure νΨ πΨ).real B := by
  have hC_meas : MeasurableSet (rbCredibleRegion νΨ πΨ πPost γ) :=
    measurableSet_rbCredibleRegion hπΨ_meas hπPost_meas
  have hCB : (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) ≤
      (densityMeasure νΨ πPost).real B := hexact.symm ▸ hB_cov
  have hdiff_post : (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ \ B) ≤
      (densityMeasure νΨ πPost).real (B \ rbCredibleRegion νΨ πΨ πPost γ) := by
    have h1 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πPost) hB_meas
      (s := rbCredibleRegion νΨ πΨ πPost γ)
    have h2 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πPost) hC_meas (s := B)
    rw [Set.inter_comm] at h2; linarith
  have h_lower := mul_prior_le_posterior_of_mem_rbCredibleRegion rfl
    (fun ψ ↦ (hπΨ_pos ψ).le) (hC_meas.diff hB_meas) Set.sdiff_subset
  have h_upper := posterior_le_mul_prior_of_not_mem_rbCredibleRegion rfl
    hπΨ_pos hπPost (hB_meas.diff hC_meas) fun ψ hψ ↦ hψ.2
  have hdiff_prior : (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ \ B) ≤
      (densityMeasure νΨ πΨ).real (B \ rbCredibleRegion νΨ πΨ πPost γ) :=
    le_of_mul_le_mul_left (h_lower.trans (hdiff_post.trans h_upper)) hthresh
  have h1 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πΨ) hB_meas
    (s := rbCredibleRegion νΨ πΨ πPost γ)
  have h2 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πΨ) hC_meas (s := B)
  rw [Set.inter_comm] at h2; linarith

/-- Prior-size minimization: for $\gamma \in (0, 1)$, when $C_{\Psi,\gamma}(x)$ has exact posterior
probability $\gamma$, $C_{\Psi,\gamma}(x)$ minimizes prior probability $\Pi_\Psi(B)$ among all
measurable sets $B$ with $\Pi_\Psi(B \mid x) \ge \gamma$. -/
theorem measureReal_prior_rbCredibleRegion_le {νΨ : Measure E} {πΨ πPost : E → ℝ} {γ : ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πΨ)] [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hγ : γ ∈ Set.Ioo 0 1)
    (hexact : (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) = γ)
    {B : Set E} (hB_meas : MeasurableSet B)
    (hB_cov : γ ≤ (densityMeasure νΨ πPost).real B) :
    (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) ≤
      (densityMeasure νΨ πΨ).real B :=
  measureReal_prior_rbCredibleRegion_le_of_pos hπΨ_meas hπPost_meas hπΨ_pos hπPost
    (rbCredibleThreshold_pos hπΨ_meas hπPost_meas hπΨ_pos hγ) hexact hB_meas hB_cov

/-- Pointwise false-value unbiasedness bound: for every $\gamma \in (0, 1]$, the prior measure of
$C_{\Psi,\gamma}(x)$ never exceeds its posterior measure:
$\Pi_\Psi(C_{\Psi,\gamma}(x)) \le \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$. -/
theorem measureReal_prior_rbCredibleRegion_le_posterior {νΨ : Measure E} {πΨ πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) ≤
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) := by
  have hC_meas : MeasurableSet (rbCredibleRegion νΨ πΨ πPost γ) :=
    measurableSet_rbCredibleRegion hπΨ_meas hπPost_meas
  by_cases hc : 1 ≤ rbCredibleThreshold νΨ πΨ πPost γ
  · have h_low := mul_prior_le_posterior_of_mem_rbCredibleRegion
      (S := rbCredibleRegion νΨ πΨ πPost γ) rfl (fun ψ ↦ (hπΨ_pos ψ).le)
      hC_meas Subset.rfl
    exact (le_mul_of_one_le_left measureReal_nonneg hc).trans h_low
  · push Not at hc
    have h_up := posterior_le_mul_prior_of_not_mem_rbCredibleRegion
      (S := (rbCredibleRegion νΨ πΨ πPost γ)ᶜ) rfl hπΨ_pos hπPost hC_meas.compl Subset.rfl
    have hc_nn : 0 ≤ rbCredibleThreshold νΨ πΨ πPost γ :=
      rbCredibleThreshold_nonneg hπΨ_meas hπPost_meas (fun ψ ↦ (hπΨ_pos ψ).le) hπPost hγ
    have hc_le_one : rbCredibleThreshold νΨ πΨ πPost γ ≤ 1 := hc.le
    have hcompl_le : (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ)ᶜ ≤
        (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)ᶜ :=
      h_up.trans (mul_le_of_le_one_left measureReal_nonneg hc_le_one)
    have hsum1 := measureReal_add_measureReal_compl (μ := densityMeasure νΨ πΨ) hC_meas
    have hsum2 := measureReal_add_measureReal_compl (μ := densityMeasure νΨ πPost) hC_meas
    rw [probReal_univ] at hsum1 hsum2
    linarith [hc_nn]

/-- Pointwise unbiasedness under exact posterior coverage: when
$\Pi_\Psi(C_{\Psi,\gamma}(x) \mid x) = \gamma$, $\Pi_\Psi(C_{\Psi,\gamma}(x)) \le \gamma$. -/
theorem measureReal_prior_rbCredibleRegion_le_of_exact {νΨ : Measure E} {πΨ πPost : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1)
    (hexact : (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) = γ) :
    (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) ≤ γ :=
  (measureReal_prior_rbCredibleRegion_le_posterior hπΨ_meas hπPost_meas hπΨ_pos hπPost hγ).trans_eq
    hexact

section FalseCoverageProbability

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- Prior probability that a measurable region procedure $B : \mathcal{X} \to \mathcal{P}(E)$ covers
an independently drawn false value $\psi' \sim \Pi_\Psi$:
$\int_\mathcal{X} \Pi_\Psi(B(x))\,m(x)\,\mu(\mathrm{d}x)$. -/
noncomputable def falseCoverageProb (νΨ : Measure E) (πΨ : E → ℝ) (μ : Measure 𝓧)
    (mPred : 𝓧 → ℝ) (B : 𝓧 → Set E) : ℝ :=
  ∫ x, (densityMeasure νΨ πΨ).real (B x) ∂(densityMeasure μ mPred)

/-- Definitional unfolding of `falseCoverageProb`. -/
lemma falseCoverageProb_def (νΨ : Measure E) (πΨ : E → ℝ) (μ : Measure 𝓧)
    (mPred : 𝓧 → ℝ) (B : 𝓧 → Set E) :
    falseCoverageProb νΨ πΨ μ mPred B =
      ∫ x, (densityMeasure νΨ πΨ).real (B x) ∂(densityMeasure μ mPred) := by rfl

private lemma integral_toReal_eq_toReal_lintegral_of_le_one {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {u : α → ℝ≥0∞} (hu_meas : Measurable u)
    (hu_le : ∀ a, u a ≤ 1) :
    ∫ a, (u a).toReal ∂ρ = (∫⁻ a, u a ∂ρ).toReal := by
  have h_aesm : AEStronglyMeasurable (fun a ↦ (u a).toReal) ρ :=
    (ENNReal.measurable_toReal.comp hu_meas).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    h_aesm]
  congr 1; refine lintegral_congr fun a ↦ ENNReal.ofReal_toReal ?_
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (hu_le a)

/-- Fubini–Tonelli representation of `falseCoverageProb`: for a jointly measurable region procedure
$B : \mathcal{X} \to \mathcal{P}(E)$, the prior-predictive integral
$\int_{\mathcal{X}} \Pi_\Psi(B(x))\,m(x)\,\mu(\mathrm{d}x)$ equals the double integral
$\int_\Theta \int_E F_\theta(\{x \mid \psi \in B(x)\})\,\Pi_\Psi(\mathrm{d}\psi)\,
\Pi(\mathrm{d}\theta)$. -/
theorem falseCoverageProb_eq_double_integral {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} [IsProbabilityMeasure (densityMeasure ν π)]
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ)
    {νΨ : Measure E} {πΨ : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    {μ : Measure 𝓧} [SFinite μ] {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1)
    {B : 𝓧 → Set E} (hB_meas : MeasurableSet {p : 𝓧 × E | p.2 ∈ B p.1}) :
    falseCoverageProb νΨ πΨ μ (priorPredictiveDensity ν π f) B =
      ∫ θ, ∫ ψ, (samplingKernel μ f hf_meas θ).real {x | ψ ∈ B x}
        ∂densityMeasure νΨ πΨ ∂densityMeasure ν π := by
  let μΨ := densityMeasure νΨ πΨ
  let G : Set (𝓧 × E) := {p | p.2 ∈ B p.1}
  have hπ_int := integral_eq_one_of_isProbabilityMeasure_densityMeasure (ν := ν) hπ_meas hπ_nn
  have hm_meas := measurable_priorPredictiveDensity (ν := ν) hπ_meas hπ_nn hf_meas hf_nn
  have huB_meas : Measurable (fun x ↦ μΨ (B x)) := by
    have heq : (fun x ↦ μΨ (B x)) =
        fun x ↦ ∫⁻ ψ, G.indicator (1 : 𝓧 × E → ℝ≥0∞) (x, ψ) ∂μΨ := by
      ext x
      have hx_meas : MeasurableSet (B x) := measurable_prodMk_left hB_meas
      exact (lintegral_indicator_one hx_meas).symm
    rw [heq]; exact (measurable_const.indicator hB_meas).lintegral_prod_right'
  have huB_le : ∀ x, μΨ (B x) ≤ 1 :=
    fun x ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  let W : Θ → ℝ≥0∞ := fun θ ↦ ∫⁻ x, ENNReal.ofReal (f θ x) * μΨ (B x) ∂μ
  have hinner_eq : (fun θ : Θ ↦
      ∫ ψ, (samplingKernel μ f hf_meas θ).real {x | ψ ∈ B x} ∂densityMeasure νΨ πΨ) =
      fun θ ↦ (W θ).toReal := funext fun θ ↦ by
    let Fθ := samplingKernel μ f hf_meas θ
    have hFθ_eq : Fθ = densityMeasure μ (f θ) := samplingKernel_apply μ f hf_meas θ
    have hfθ : Measurable (f θ) := hf_meas.comp measurable_prodMk_left
    have _ : IsProbabilityMeasure Fθ :=
      hFθ_eq ▸ isProbabilityMeasure_densityMeasure (hf_nn θ) (hf_int θ)
    have hv_meas : Measurable (fun ψ ↦ Fθ {x | ψ ∈ B x}) := by
      have heq : (fun ψ ↦ Fθ {x | ψ ∈ B x}) =
          fun ψ ↦ ∫⁻ x, G.indicator (1 : 𝓧 × E → ℝ≥0∞) (x, ψ) ∂Fθ := by
        ext ψ
        have hψ_meas : MeasurableSet {x : 𝓧 | ψ ∈ B x} := measurable_prodMk_right hB_meas
        exact (lintegral_indicator_one hψ_meas).symm
      rw [heq]; exact (measurable_const.indicator hB_meas).lintegral_prod_left'
    have hv_le : ∀ ψ, Fθ {x | ψ ∈ B x} ≤ 1 :=
      fun ψ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [show (fun ψ ↦ (samplingKernel μ f hf_meas θ).real {x | ψ ∈ B x}) =
        fun ψ ↦ (Fθ {x | ψ ∈ B x}).toReal from rfl,
      integral_toReal_eq_toReal_lintegral_of_le_one hv_meas hv_le]
    congr 1
    have hprod1 : (Fθ.prod μΨ) G = ∫⁻ x, μΨ (B x) ∂Fθ := Measure.prod_apply hB_meas
    have hprod2 : (Fθ.prod μΨ) G = ∫⁻ ψ, Fθ {x | ψ ∈ B x} ∂μΨ := Measure.prod_apply_symm hB_meas
    change ∫⁻ ψ, Fθ {x | ψ ∈ B x} ∂μΨ = W θ
    rw [← hprod2, hprod1, hFθ_eq, lintegral_densityMeasure hfθ huB_meas]
  rw [hinner_eq]
  have hW_meas : Measurable W :=
    ((ENNReal.measurable_ofReal.comp hf_meas).mul
      (huB_meas.comp measurable_snd)).lintegral_prod_right'
  have hW_le : ∀ θ, W θ ≤ 1 := fun θ ↦ by
    have _ : IsProbabilityMeasure (densityMeasure μ (f θ)) :=
      isProbabilityMeasure_densityMeasure (hf_nn θ) (hf_int θ)
    have hfθ : Measurable (f θ) := hf_meas.comp measurable_prodMk_left
    change W θ ≤ 1
    dsimp only [W]
    rw [← lintegral_densityMeasure hfθ huB_meas]
    exact (lintegral_mono huB_le).trans_eq (by simp)
  rw [falseCoverageProb_def,
    show (fun x ↦ (densityMeasure νΨ πΨ).real (B x)) = fun x ↦ (μΨ (B x)).toReal from rfl,
    integral_toReal_eq_toReal_lintegral_of_le_one huB_meas huB_le,
    integral_toReal_eq_toReal_lintegral_of_le_one hW_meas hW_le]
  congr 1
  rw [lintegral_densityMeasure hm_meas huB_meas, lintegral_densityMeasure hπ_meas hW_meas]
  have h1 : ∀ θ, ENNReal.ofReal (π θ) * W θ =
      ∫⁻ x, ENNReal.ofReal (π θ * f θ x) * μΨ (B x) ∂μ := fun θ ↦ by
    have hprod_θ : Measurable (fun x ↦ ENNReal.ofReal (f θ x) * μΨ (B x)) :=
      (ENNReal.measurable_ofReal.comp (hf_meas.comp measurable_prodMk_left)).mul huB_meas
    dsimp only [W]
    rw [← lintegral_const_mul _ hprod_θ]
    refine lintegral_congr fun x ↦ ?_
    rw [← mul_assoc, ENNReal.ofReal_mul (hπ_nn θ)]
  simp_rw [h1]
  have hj : Measurable (Function.uncurry fun θ x ↦ ENNReal.ofReal (π θ * f θ x) * μΨ (B x)) :=
    (ENNReal.measurable_ofReal.comp ((hπ_meas.comp measurable_fst).mul hf_meas)).mul
      (huB_meas.comp measurable_snd)
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_integrable_mul_sampling hπ_meas hπ_nn hπ_int hf_meas hf_nn hf_int] with x hx
  have hprod_x : Measurable (fun θ ↦ ENNReal.ofReal (π θ * f θ x)) :=
    ENNReal.measurable_ofReal.comp (hπ_meas.mul (hf_meas.comp measurable_prodMk_right))
  rw [lintegral_mul_const _ hprod_x,
    ← ofReal_integral_eq_lintegral_ofReal hx
      (Eventually.of_forall fun θ ↦ mul_nonneg (hπ_nn θ) (hf_nn θ x)),
    ← priorPredictiveDensity_apply]

/-- Marginal-model form of `falseCoverageProb_eq_double_integral` when the marginal model
$(\nu_\Psi, \pi_\Psi, m(\cdot \mid \psi))$ satisfies the marginal set-integral relation along
$\Psi : \Theta \to E$. -/
theorem falseCoverageProb_marginal_eq_double_integral {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} [SFinite ν] {π : Θ → ℝ} [IsProbabilityMeasure (densityMeasure ν π)]
    (hπ_meas : Measurable π) (hπ_nn : ∀ θ, 0 ≤ π θ) {Ψ : Θ → E}
    {νΨ : Measure E} {πΨ : E → ℝ} [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    {μ : Measure 𝓧} [SFinite μ] {f : Θ → 𝓧 → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, ∫ x, f θ x ∂μ = 1)
    {mCond : E → 𝓧 → ℝ}
    (hmarg : ∀ (x : 𝓧) (A : Set E), MeasurableSet A →
      ∫ ψ in A, πΨ ψ * mCond ψ x ∂νΨ = ∫ θ in Ψ ⁻¹' A, π θ * f θ x ∂ν)
    {B : 𝓧 → Set E} (hB_meas : MeasurableSet {p : 𝓧 × E | p.2 ∈ B p.1}) :
    falseCoverageProb νΨ πΨ μ (priorPredictiveDensity νΨ πΨ mCond) B =
      ∫ θ, ∫ ψ, (samplingKernel μ f hf_meas θ).real {x | ψ ∈ B x}
        ∂densityMeasure νΨ πΨ ∂densityMeasure ν π := by
  have hm_eq : priorPredictiveDensity νΨ πΨ mCond = priorPredictiveDensity ν π f :=
    funext fun x ↦ priorPredictiveDensity_eq_of_marginal (hmarg x)
  rw [hm_eq]
  exact falseCoverageProb_eq_double_integral hπ_meas hπ_nn hf_meas hf_nn hf_int hB_meas

private lemma measurable_posteriorDensity_slice {νΨ : Measure E} {πΨ : E → ℝ}
    {mCond : E → 𝓧 → ℝ} (hπΨ_meas : Measurable πΨ)
    (hmCond_meas : Measurable (Function.uncurry mCond)) (x : 𝓧) :
    Measurable (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) := by
  have heq : (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) =
      fun ψ ↦ (πΨ ψ * mCond ψ x) / priorPredictiveDensity νΨ πΨ mCond x := by
    ext ψ; rw [posteriorDensity_apply]
  rw [heq]
  exact (hπΨ_meas.mul (hmCond_meas.comp measurable_prodMk_right)).div_const _

private lemma measurableSet_rbCredibleRegion_graph {νΨ : Measure E} [SFinite νΨ]
    {πΨ : E → ℝ} {mCond : E → 𝓧 → ℝ} {γ : ℝ}
    (hπΨ_meas : Measurable πΨ) (hπΨ_pos : ∀ ψ, 0 < πΨ ψ)
    (hmCond_meas : Measurable (Function.uncurry mCond)) (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x)
    (hγ : γ ∈ Set.Ioc 0 1) :
    MeasurableSet {p : 𝓧 × E |
      p.2 ∈ rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ p.1) γ} := by
  let mPred := priorPredictiveDensity νΨ πΨ mCond
  have hm_meas := measurable_priorPredictiveDensity (ν := νΨ) hπΨ_meas (fun ψ ↦ (hπΨ_pos ψ).le)
    hmCond_meas hmCond_nn
  let post : 𝓧 × E → ℝ := fun p ↦ posteriorDensity νΨ πΨ mCond p.2 p.1
  have hpost_meas : Measurable post := by
    have heq : post = fun p ↦ (πΨ p.2 * mCond p.2 p.1) / mPred p.1 := by
      ext p; simp [post, mPred, posteriorDensity_apply]
    rw [heq]
    exact ((hπΨ_meas.comp measurable_snd).mul (hmCond_meas.comp measurable_swap)).div
      (hm_meas.comp measurable_fst)
  let RB : 𝓧 × E → ℝ := fun p ↦ relativeBeliefRatio πΨ
    (fun ζ ↦ posteriorDensity νΨ πΨ mCond ζ p.1) p.2
  have hRB_meas : Measurable RB := by
    have heq : RB = fun p ↦ post p / πΨ p.2 := by ext p; simp [RB, post]
    rw [heq]; exact hpost_meas.div (hπΨ_meas.comp measurable_snd)
  have hg_meas : Measurable (fun x ↦
      rbCredibleThreshold νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ) := by
    refine measurable_of_Ici fun t ↦ ?_
    let St : Set (𝓧 × E) := {p | t ≤ RB p}
    have hSt : MeasurableSet St := measurableSet_le measurable_const hRB_meas
    let Ft : 𝓧 → ℝ := fun x ↦
      (densityMeasure νΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x)).real {ψ | t ≤ RB (x, ψ)}
    have hFt_meas : Measurable Ft := by
      have heq : Ft = fun x ↦ (∫⁻ ψ, St.indicator (fun p ↦ ENNReal.ofReal (post p)) (x, ψ)
          ∂νΨ).toReal := by
        ext x
        have hxSt : MeasurableSet {ψ : E | t ≤ RB (x, ψ)} := measurable_prodMk_left hSt
        rw [show Ft x =
            (densityMeasure νΨ (fun ψ ↦ post (x, ψ)) {ψ | t ≤ RB (x, ψ)}).toReal from rfl,
          densityMeasure_apply _ _ hxSt, ← lintegral_indicator hxSt]
        rfl
      rw [heq]
      exact ENNReal.measurable_toReal.comp
        ((ENNReal.measurable_ofReal.comp hpost_meas).indicator hSt).lintegral_prod_right'
    have hset_eq : (fun x ↦
        rbCredibleThreshold νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ) ⁻¹' Ici t =
        ({x | 0 < mPred x} ∩ {x | γ ≤ Ft x}) ∪ ({x | mPred x ≤ 0} ∩ {x | t ≤ 0}) := by
      ext x; simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_ofPred_eq]
      by_cases hm_pos : 0 < mPred x
      · have hnot_le : ¬ mPred x ≤ 0 := not_le.mpr hm_pos
        simp only [hm_pos, true_and, hnot_le, false_and, or_false]
        have _ : IsProbabilityMeasure
            (densityMeasure νΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x)) :=
          isProbabilityMeasure_posteriorDensity hm_pos (fun ψ ↦ (hπΨ_pos ψ).le) (hmCond_nn · x)
        have hslice := measurable_posteriorDensity_slice (νΨ := νΨ) hπΨ_meas hmCond_meas x
        have hpost_nn : ∀ ψ, 0 ≤ posteriorDensity νΨ πΨ mCond ψ x :=
          fun ψ ↦ posteriorDensity_nonneg (fun ζ ↦ (hπΨ_pos ζ).le) (hmCond_nn · x)
        have hbdd := rbCredibleThresholdSet_bddAbove (νΨ := νΨ) (πΨ := πΨ) hπΨ_meas hslice hγ.1
        refine ⟨fun hle ↦ ?_, fun hge ↦ by rw [rbCredibleThreshold_def]; exact le_csSup hbdd hge⟩
        have hsup := le_measureReal_rbCredibleRegion (νΨ := νΨ) hπΨ_meas hslice
          (fun ψ ↦ (hπΨ_pos ψ).le) hpost_nn hγ
        exact hsup.trans (measureReal_mono fun ψ hψ ↦ le_trans hle (mem_rbCredibleRegion_iff.mp hψ))
      · have hm_le : mPred x ≤ 0 := not_lt.mp hm_pos
        have hm_zero : priorPredictiveDensity νΨ πΨ mCond x = 0 :=
          le_antisymm hm_le (priorPredictiveDensity_nonneg (fun ψ ↦ (hπΨ_pos ψ).le) (hmCond_nn · x))
        have hpost_zero : (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) = 0 := by
          ext ψ; rw [posteriorDensity_apply, hm_zero, div_zero]; rfl
        have hthresh0 :
            rbCredibleThreshold νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ = 0 := by
          rw [rbCredibleThreshold_def, hpost_zero]
          have hemp : {c : ℝ | γ ≤ (densityMeasure νΨ (0 : E → ℝ)).real
              {ψ | c ≤ relativeBeliefRatio πΨ 0 ψ}} = ∅ := by
            ext c; simp only [densityMeasure_zero, measureReal_zero_apply, mem_ofPred_eq,
              mem_empty_iff_false, iff_false, not_le]
            exact hγ.1
          rw [hemp, Real.sSup_empty]
        rw [hthresh0]
        simp [hm_pos, hm_le]
    rw [hset_eq]
    exact ((measurableSet_lt measurable_const hm_meas).inter
      (measurableSet_le measurable_const hFt_meas)).union
      ((measurableSet_le hm_meas measurable_const).inter
        (measurableSet_le measurable_const measurable_const))
  have hgraph : {p : 𝓧 × E |
      p.2 ∈ rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ p.1) γ} =
      {p : 𝓧 × E | rbCredibleThreshold νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ p.1) γ ≤
        RB p} := by
    ext p; simp [mem_rbCredibleRegion_iff, RB]
  rw [hgraph]
  exact measurableSet_le (hg_meas.comp measurable_fst) hRB_meas

private lemma integrable_prior_measureReal_of_measurableSet {νΨ : Measure E} {πΨ : E → ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πΨ)] {ρ : Measure 𝓧} [IsFiniteMeasure ρ]
    {B : 𝓧 → Set E} (hB_meas : MeasurableSet {p : 𝓧 × E | p.2 ∈ B p.1}) :
    Integrable (fun x ↦ (densityMeasure νΨ πΨ).real (B x)) ρ := by
  let μΨ := densityMeasure νΨ πΨ
  have hu_meas : Measurable (fun x ↦ μΨ (B x)) := by
    have heq : (fun x ↦ μΨ (B x)) =
        fun x ↦ ∫⁻ ψ, {p : 𝓧 × E | p.2 ∈ B p.1}.indicator (1 : 𝓧 × E → ℝ≥0∞) (x, ψ) ∂μΨ := by
      ext x
      have hx_meas : MeasurableSet (B x) := measurable_prodMk_left hB_meas
      exact (lintegral_indicator_one hx_meas).symm
    rw [heq]; exact (measurable_const.indicator hB_meas).lintegral_prod_right'
  have hreal_meas : Measurable (fun x ↦ (densityMeasure νΨ πΨ).real (B x)) := by
    have heq : (fun x ↦ (densityMeasure νΨ πΨ).real (B x)) = fun x ↦ (μΨ (B x)).toReal :=
      funext fun _ ↦ measureReal_def _ _
    rw [heq]; exact ENNReal.measurable_toReal.comp hu_meas
  refine Integrable.of_bound hreal_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma ae_pos_priorPredictiveDensity {νΨ : Measure E} [SFinite νΨ] {πΨ : E → ℝ}
    (μ : Measure 𝓧) {mCond : E → 𝓧 → ℝ} (hπΨ_meas : Measurable πΨ) (hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ)
    (hmCond_meas : Measurable (Function.uncurry mCond)) (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x) :
    ∀ᵐ x ∂densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond),
      0 < priorPredictiveDensity νΨ πΨ mCond x := by
  have hm_meas := measurable_priorPredictiveDensity (ν := νΨ) hπΨ_meas hπΨ_nn hmCond_meas hmCond_nn
  rw [ae_iff]
  have heq : {x : 𝓧 | ¬ 0 < priorPredictiveDensity νΨ πΨ mCond x} =
      {x : 𝓧 | priorPredictiveDensity νΨ πΨ mCond x ≤ 0} := by ext x; simp
  rw [heq, densityMeasure_apply _ _ (measurableSet_le hm_meas measurable_const)]
  exact setLIntegral_eq_zero (measurableSet_le hm_meas measurable_const) fun x hx ↦
    ENNReal.ofReal_eq_zero.mpr hx

/-- Prior-predictive unbiasedness against false values: under exact posterior coverage $\gamma \in
(0, 1]$ for $m$-a.e. $x$, the false-value coverage probability of $C_{\Psi,\gamma}$ is bounded above
by $\gamma$. -/
theorem falseCoverageProb_rbCredibleRegion_le {νΨ : Measure E} [SFinite νΨ] {πΨ : E → ℝ}
    {μ : Measure 𝓧} [SFinite μ] {mCond : E → 𝓧 → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    (hπΨ_meas : Measurable πΨ) (hπΨ_pos : ∀ ψ, 0 < πΨ ψ)
    (hmCond_meas : Measurable (Function.uncurry mCond)) (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x)
    (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1) (hγ : γ ∈ Set.Ioc 0 1)
    (hexact : ∀ᵐ x ∂densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond),
      (densityMeasure νΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x)).real
        (rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ) = γ) :
    falseCoverageProb νΨ πΨ μ (priorPredictiveDensity νΨ πΨ mCond)
      (fun x ↦ rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ) ≤ γ := by
  have hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ := fun ψ ↦ (hπΨ_pos ψ).le
  have hπΨ_int := integral_eq_one_of_isProbabilityMeasure_densityMeasure (ν := νΨ) hπΨ_meas hπΨ_nn
  have hm_int := integral_priorPredictiveDensity_eq_one hπΨ_meas hπΨ_nn hπΨ_int hmCond_meas
    hmCond_nn hmCond_int
  have _ : IsProbabilityMeasure (densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond)) :=
    isProbabilityMeasure_densityMeasure
      (fun x ↦ priorPredictiveDensity_nonneg hπΨ_nn (hmCond_nn · x)) hm_int
  have hint_prior := integrable_prior_measureReal_of_measurableSet (νΨ := νΨ) (πΨ := πΨ)
    (ρ := densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond))
    (B := fun x ↦ rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ)
    (measurableSet_rbCredibleRegion_graph (νΨ := νΨ) hπΨ_meas hπΨ_pos hmCond_meas hmCond_nn hγ)
  have hle : ∀ᵐ x ∂densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond),
      (densityMeasure νΨ πΨ).real
        (rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ) ≤ γ := by
    filter_upwards [ae_pos_priorPredictiveDensity μ hπΨ_meas hπΨ_nn hmCond_meas hmCond_nn, hexact]
      with x hm_pos hx_eq
    have _ := isProbabilityMeasure_posteriorDensity hm_pos hπΨ_nn (hmCond_nn · x)
    have hpost_meas := measurable_posteriorDensity_slice (νΨ := νΨ) hπΨ_meas hmCond_meas x
    have hpost_nn : ∀ ψ, 0 ≤ posteriorDensity νΨ πΨ mCond ψ x :=
      fun ψ ↦ posteriorDensity_nonneg hπΨ_nn (hmCond_nn · x)
    exact measureReal_prior_rbCredibleRegion_le_of_exact hπΨ_meas hpost_meas hπΨ_pos
      hpost_nn hγ hx_eq
  calc
    falseCoverageProb νΨ πΨ μ (priorPredictiveDensity νΨ πΨ mCond)
        (fun x ↦ rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ)
      ≤ ∫ _ : 𝓧, γ ∂densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond) :=
        integral_mono_ae hint_prior (integrable_const γ) hle
    _ = γ := by simp

/-- False-value coverage optimality: for $\gamma \in (0, 1)$, $C_{\Psi,\gamma}$ minimizes
`falseCoverageProb` among all jointly measurable $\gamma$-credible region procedures
$B : \mathcal{X} \to \mathcal{P}(E)$. -/
theorem falseCoverageProb_rbCredibleRegion_le_of_credible {νΨ : Measure E} [SFinite νΨ]
    {πΨ : E → ℝ} {μ : Measure 𝓧} [SFinite μ] {mCond : E → 𝓧 → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    (hπΨ_meas : Measurable πΨ) (hπΨ_pos : ∀ ψ, 0 < πΨ ψ)
    (hmCond_meas : Measurable (Function.uncurry mCond)) (hmCond_nn : ∀ ψ x, 0 ≤ mCond ψ x)
    (hmCond_int : ∀ ψ, ∫ x, mCond ψ x ∂μ = 1) (hγ : γ ∈ Set.Ioo 0 1)
    (hexact : ∀ᵐ x ∂densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond),
      (densityMeasure νΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x)).real
        (rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ) = γ)
    {B : 𝓧 → Set E} (hB_meas : MeasurableSet {p : 𝓧 × E | p.2 ∈ B p.1})
    (hB_cov : ∀ᵐ x ∂densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond),
      γ ≤ (densityMeasure νΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x)).real (B x)) :
    falseCoverageProb νΨ πΨ μ (priorPredictiveDensity νΨ πΨ mCond)
      (fun x ↦ rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ) ≤
      falseCoverageProb νΨ πΨ μ (priorPredictiveDensity νΨ πΨ mCond) B := by
  have hπΨ_nn : ∀ ψ, 0 ≤ πΨ ψ := fun ψ ↦ (hπΨ_pos ψ).le
  have hπΨ_int := integral_eq_one_of_isProbabilityMeasure_densityMeasure (ν := νΨ) hπΨ_meas hπΨ_nn
  have hm_int := integral_priorPredictiveDensity_eq_one hπΨ_meas hπΨ_nn hπΨ_int hmCond_meas
    hmCond_nn hmCond_int
  have _ : IsProbabilityMeasure (densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond)) :=
    isProbabilityMeasure_densityMeasure
      (fun x ↦ priorPredictiveDensity_nonneg hπΨ_nn (hmCond_nn · x)) hm_int
  have hint_C := integrable_prior_measureReal_of_measurableSet (νΨ := νΨ) (πΨ := πΨ)
    (ρ := densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond))
    (B := fun x ↦ rbCredibleRegion νΨ πΨ (fun ψ ↦ posteriorDensity νΨ πΨ mCond ψ x) γ)
    (measurableSet_rbCredibleRegion_graph (νΨ := νΨ) hπΨ_meas hπΨ_pos hmCond_meas hmCond_nn
      ⟨hγ.1, hγ.2.le⟩)
  have hint_B := integrable_prior_measureReal_of_measurableSet (νΨ := νΨ) (πΨ := πΨ)
    (ρ := densityMeasure μ (priorPredictiveDensity νΨ πΨ mCond)) hB_meas
  refine integral_mono_ae hint_C hint_B ?_
  filter_upwards [ae_pos_priorPredictiveDensity μ hπΨ_meas hπΨ_nn hmCond_meas hmCond_nn,
    hexact, hB_cov] with x hm_pos hx_eq hcov
  have _ := isProbabilityMeasure_posteriorDensity hm_pos hπΨ_nn (hmCond_nn · x)
  have hpost_meas := measurable_posteriorDensity_slice (νΨ := νΨ) hπΨ_meas hmCond_meas x
  have hpost_nn : ∀ ψ, 0 ≤ posteriorDensity νΨ πΨ mCond ψ x :=
    fun ψ ↦ posteriorDensity_nonneg hπΨ_nn (hmCond_nn · x)
  exact measureReal_prior_rbCredibleRegion_le hπΨ_meas hpost_meas hπΨ_pos hpost_nn hγ hx_eq
    (measurable_prodMk_left hB_meas) hcov

end FalseCoverageProbability

/-- Posterior probability maximization at fixed prior size: among all measurable sets $B$ with
$\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x))$, the relative belief region $C_{\Psi,\gamma}(x)$
maximizes the posterior probability $\Pi_\Psi(B \mid x)$. -/
theorem measureReal_posterior_le_rbCredibleRegion {νΨ : Measure E} {πΨ πPost : E → ℝ} {γ : ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πΨ)] [IsFiniteMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    {B : Set E} (hB_meas : MeasurableSet B)
    (hprior_eq : (densityMeasure νΨ πΨ).real B =
      (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)) :
    (densityMeasure νΨ πPost).real B ≤
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) := by
  have hC_meas : MeasurableSet (rbCredibleRegion νΨ πΨ πPost γ) :=
    measurableSet_rbCredibleRegion hπΨ_meas hπPost_meas
  have hdiff_prior : (densityMeasure νΨ πΨ).real (B \ rbCredibleRegion νΨ πΨ πPost γ) =
      (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ \ B) := by
    have h1 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πΨ) hC_meas (s := B)
    have h2 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πΨ) hB_meas
      (s := rbCredibleRegion νΨ πΨ πPost γ)
    rw [Set.inter_comm] at h2; linarith
  have h_up := posterior_le_mul_prior_of_not_mem_rbCredibleRegion rfl
    hπΨ_pos hπPost (hB_meas.diff hC_meas) fun ψ hψ ↦ hψ.2
  have h_low := mul_prior_le_posterior_of_mem_rbCredibleRegion rfl
    (fun ψ ↦ (hπΨ_pos ψ).le) (hC_meas.diff hB_meas) Set.sdiff_subset
  have hdiff_post : (densityMeasure νΨ πPost).real (B \ rbCredibleRegion νΨ πΨ πPost γ) ≤
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ \ B) := by
    rw [← hdiff_prior] at h_low
    exact h_up.trans h_low
  have h1 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πPost) hC_meas (s := B)
  have h2 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πPost) hB_meas
    (s := rbCredibleRegion νΨ πΨ πPost γ)
  rw [Set.inter_comm] at h2; linarith

/-- Maximization of set relative belief ratio: among all measurable sets $B$ with positive equal
prior probability $\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x)) > 0$, $C_{\Psi,\gamma}(x)$ maximizes
`setRelativeBeliefRatio`. -/
theorem setRelativeBeliefRatio_le_rbCredibleRegion {νΨ : Measure E} {πΨ πPost : E → ℝ} {γ : ℝ}
    [IsFiniteMeasure (densityMeasure νΨ πΨ)] [IsFiniteMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (hprior_pos : 0 < (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ))
    {B : Set E} (hB_meas : MeasurableSet B)
    (hprior_eq : (densityMeasure νΨ πΨ).real B =
      (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)) :
    setRelativeBeliefRatio (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost) B ≤
      setRelativeBeliefRatio (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost)
        (rbCredibleRegion νΨ πΨ πPost γ) := by
  simp only [setRelativeBeliefRatio_apply, hprior_eq]
  exact div_le_div_of_nonneg_right (measureReal_posterior_le_rbCredibleRegion hπΨ_meas hπPost_meas
    hπΨ_pos hπPost hB_meas hprior_eq) hprior_pos.le

/-- Bayes factor of a subset $B \subseteq E$:
$BF(B) = \frac{\Pi_\Psi(B \mid x)\,\Pi_\Psi(B^c)}{\Pi_\Psi(B^c \mid x)\,\Pi_\Psi(B)}$. -/
noncomputable def bayesFactor (μΨ μPost : Measure E) (B : Set E) : ℝ :=
  (μPost.real B * μΨ.real Bᶜ) / (μPost.real Bᶜ * μΨ.real B)

/-- Definitional unfolding of `bayesFactor`. -/
lemma bayesFactor_def (μΨ μPost : Measure E) (B : Set E) :
    bayesFactor μΨ μPost B = (μPost.real B * μΨ.real Bᶜ) / (μPost.real Bᶜ * μΨ.real B) := by rfl

/-- Evaluation of `bayesFactor` on $B$. -/
@[simp, grind =]
lemma bayesFactor_apply (μΨ μPost : Measure E) (B : Set E) :
    bayesFactor μΨ μPost B = (μPost.real B * μΨ.real Bᶜ) / (μPost.real Bᶜ * μΨ.real B) := by rfl

/-- Maximization of Bayes factor: among all measurable sets $B$ with $\Pi_\Psi(B) =
\Pi_\Psi(C_{\Psi,\gamma}(x)) \in (0, 1)$, when $\Pi_\Psi(C_{\Psi,\gamma}(x)^c \mid x) > 0$,
$C_{\Psi,\gamma}(x)$ maximizes `bayesFactor`. -/
theorem bayesFactor_le_rbCredibleRegion {νΨ : Measure E} {πΨ πPost : E → ℝ} {γ : ℝ}
    [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (hprior_pos : 0 < (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ))
    (hpost_compl_pos : 0 < (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ)ᶜ)
    {B : Set E} (hB_meas : MeasurableSet B)
    (hprior_eq : (densityMeasure νΨ πΨ).real B =
      (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)) :
    bayesFactor (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost) B ≤
      bayesFactor (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost)
        (rbCredibleRegion νΨ πΨ πPost γ) := by
  have hC_meas : MeasurableSet (rbCredibleRegion νΨ πΨ πPost γ) :=
    measurableSet_rbCredibleRegion hπΨ_meas hπPost_meas
  have hpost_le : (densityMeasure νΨ πPost).real B ≤
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) :=
    measureReal_posterior_le_rbCredibleRegion hπΨ_meas hπPost_meas hπΨ_pos hπPost hB_meas hprior_eq
  have hcompl_prior : (densityMeasure νΨ πΨ).real Bᶜ =
      (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)ᶜ := by
    have h1 := measureReal_add_measureReal_compl (μ := densityMeasure νΨ πΨ) hB_meas
    have h2 := measureReal_add_measureReal_compl (μ := densityMeasure νΨ πΨ) hC_meas
    rw [probReal_univ] at h1 h2; linarith
  have hcompl_post : (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ)ᶜ ≤
      (densityMeasure νΨ πPost).real Bᶜ := by
    have h1 := measureReal_add_measureReal_compl (μ := densityMeasure νΨ πPost) hB_meas
    have h2 := measureReal_add_measureReal_compl (μ := densityMeasure νΨ πPost) hC_meas
    rw [probReal_univ] at h1 h2; linarith
  rw [bayesFactor_apply, bayesFactor_apply, hprior_eq, hcompl_prior]
  refine div_le_div₀ (mul_nonneg measureReal_nonneg measureReal_nonneg)
    (mul_le_mul_of_nonneg_right hpost_le measureReal_nonneg)
    (mul_pos hpost_compl_pos hprior_pos)
    (mul_le_mul_of_nonneg_right hcompl_post hprior_pos.le)

/-- Maximization of set relative belief ratio among all regions of at least equal prior size:
for every measurable $B$ with $0 < \Pi_\Psi(C_{\Psi,\gamma}(x)) \le \Pi_\Psi(B)$,
$RB_\Psi(B \mid x) \le RB_\Psi(C_{\Psi,\gamma}(x) \mid x)$. -/
theorem setRelativeBeliefRatio_le_rbCredibleRegion_of_prior_le {νΨ : Measure E} {πΨ πPost : E → ℝ}
    {γ : ℝ} [IsFiniteMeasure (densityMeasure νΨ πΨ)] [IsFiniteMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ)
    (hprior_pos : 0 < (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ))
    {B : Set E} (hB_meas : MeasurableSet B)
    (hprior_le : (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) ≤
      (densityMeasure νΨ πΨ).real B) :
    setRelativeBeliefRatio (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost) B ≤
      setRelativeBeliefRatio (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost)
        (rbCredibleRegion νΨ πΨ πPost γ) := by
  let c := rbCredibleThreshold νΨ πΨ πPost γ
  have hC_meas : MeasurableSet (rbCredibleRegion νΨ πΨ πPost γ) :=
    measurableSet_rbCredibleRegion hπΨ_meas hπPost_meas
  have h_up := posterior_le_mul_prior_of_not_mem_rbCredibleRegion (c := c) rfl
    hπΨ_pos hπPost (hB_meas.diff hC_meas) fun _ hψ ↦ hψ.2
  have h_low := mul_prior_le_posterior_of_mem_rbCredibleRegion (c := c) rfl
    (fun ψ ↦ (hπΨ_pos ψ).le) (hC_meas.diff hB_meas) Set.sdiff_subset
  have h_all := mul_prior_le_posterior_of_mem_rbCredibleRegion (c := c) rfl
    (fun ψ ↦ (hπΨ_pos ψ).le) hC_meas Subset.rfl
  have hp1 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πΨ) hC_meas (s := B)
  have hp2 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πΨ) hB_meas
    (s := rbCredibleRegion νΨ πΨ πPost γ)
  rw [Set.inter_comm] at hp2
  have hq1 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πPost) hC_meas (s := B)
  have hq2 := measureReal_inter_add_sdiff (μ := densityMeasure νΨ πPost) hB_meas
    (s := rbCredibleRegion νΨ πΨ πPost γ)
  rw [Set.inter_comm] at hq2
  have hp_diff :
      (densityMeasure νΨ πΨ).real B -
        (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) =
      (densityMeasure νΨ πΨ).real (B \ rbCredibleRegion νΨ πΨ πPost γ) -
        (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ \ B) := by
    linarith
  have hdiff_post :
      (densityMeasure νΨ πPost).real B -
        (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) ≤
      c * ((densityMeasure νΨ πΨ).real B -
        (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)) := by
    rw [hp_diff, mul_sub]
    linarith
  have hB_pos : 0 < (densityMeasure νΨ πΨ).real B := hprior_pos.trans_le hprior_le
  rw [setRelativeBeliefRatio_apply, setRelativeBeliefRatio_apply,
    div_le_div_iff₀ hB_pos hprior_pos]
  have hmul1 := mul_le_mul_of_nonneg_left hdiff_post hprior_pos.le
  have hmul2 := mul_le_mul_of_nonneg_right h_all (sub_nonneg.mpr hprior_le)
  have hassoc :
      (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) *
        (c * ((densityMeasure νΨ πΨ).real B -
          (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ))) =
      c * (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) *
        ((densityMeasure νΨ πΨ).real B -
          (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)) := by
    ring
  have hcomb :
      (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) *
        ((densityMeasure νΨ πPost).real B -
          (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ)) ≤
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) *
        ((densityMeasure νΨ πΨ).real B -
          (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)) := by
    calc
      _ ≤ _ := hmul1
      _ = _ := hassoc
      _ ≤ _ := hmul2
  linarith [
    show (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) *
        ((densityMeasure νΨ πPost).real B -
          (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ)) =
      (densityMeasure νΨ πPost).real B *
        (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) -
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) *
        (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) by ring,
    show (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) *
        ((densityMeasure νΨ πΨ).real B -
          (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ)) =
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) *
        (densityMeasure νΨ πΨ).real B -
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ) *
        (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ) by ring]

/-- Maximization of set relative belief ratio among measurable sets $B$ satisfying
$\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$: because $\Pi_\Psi(C_{\Psi,\gamma}(x)) \le
\Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$, $RB_\Psi(B \mid x) \le RB_\Psi(C_{\Psi,\gamma}(x) \mid x)$
holds whenever $\Pi_\Psi(C_{\Psi,\gamma}(x)) > 0$. -/
theorem setRelativeBeliefRatio_le_rbCredibleRegion_of_eq_posterior {νΨ : Measure E}
    {πΨ πPost : E → ℝ} {γ : ℝ} [IsProbabilityMeasure (densityMeasure νΨ πΨ)]
    [IsProbabilityMeasure (densityMeasure νΨ πPost)]
    (hπΨ_meas : Measurable πΨ) (hπPost_meas : Measurable πPost)
    (hπΨ_pos : ∀ ψ, 0 < πΨ ψ) (hπPost : ∀ ψ, 0 ≤ πPost ψ) (hγ : γ ∈ Set.Ioc 0 1)
    (hprior_pos : 0 < (densityMeasure νΨ πΨ).real (rbCredibleRegion νΨ πΨ πPost γ))
    {B : Set E} (hB_meas : MeasurableSet B)
    (hprior_eq_post : (densityMeasure νΨ πΨ).real B =
      (densityMeasure νΨ πPost).real (rbCredibleRegion νΨ πΨ πPost γ)) :
    setRelativeBeliefRatio (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost) B ≤
      setRelativeBeliefRatio (densityMeasure νΨ πΨ) (densityMeasure νΨ πPost)
        (rbCredibleRegion νΨ πΨ πPost γ) :=
  setRelativeBeliefRatio_le_rbCredibleRegion_of_prior_le hπΨ_meas hπPost_meas hπΨ_pos hπPost
    hprior_pos hB_meas
    ((measureReal_prior_rbCredibleRegion_le_posterior hπΨ_meas hπPost_meas hπΨ_pos hπPost
      hγ).trans_eq hprior_eq_post.symm)

/-- Counterexample to Bayes factor maximization under the posterior-size condition
$\Pi_\Psi(B) = \Pi_\Psi(C_{\Psi,\gamma}(x) \mid x)$: on `Fin 4` with uniform prior $\pi_\Psi \equiv
1/4$ and strictly positive Bernoulli sampling density, at $x = \mathrm{true}$ and $\gamma = 3/4$,
$C_{\Psi,3/4}(x) = \{0\}$ has exact posterior coverage $\Pi_\Psi(C_{\Psi,3/4}(x) \mid x) = 3/4$, and
$B = \{3\}^c$ satisfies $\Pi_\Psi(B) = 3/4 = \Pi_\Psi(C_{\Psi,3/4}(x) \mid x)$ yet has strictly
larger Bayes factor ($95/3 > 9$). -/
theorem exists_printed_bayesFactor_gt_rbCredibleRegion :
    ∃ (πΨ : Fin 4 → ℝ) (f : Fin 4 → Bool → ℝ) (B : Set (Fin 4)),
      (∀ θ, 0 < πΨ θ) ∧ (∑ θ : Fin 4, πΨ θ = 1) ∧
      (∀ θ x, 0 < f θ x) ∧ (∀ θ, ∑ x : Bool, f θ x = 1) ∧
      let πPost : Fin 4 → ℝ := fun θ ↦ posteriorDensity Measure.count πΨ f θ true
      let μΨ : Measure (Fin 4) := densityMeasure Measure.count πΨ
      let μPost : Measure (Fin 4) := densityMeasure Measure.count πPost
      let C : Set (Fin 4) := rbCredibleRegion Measure.count πΨ πPost (3 / 4)
      MeasurableSet B ∧ μPost.real C = 3 / 4 ∧ μΨ.real B = μPost.real C ∧
        bayesFactor μΨ μPost C < bayesFactor μΨ μPost B := by
  let πΨ : Fin 4 → ℝ := fun _ ↦ 1 / 4
  let p : Fin 4 → ℝ := fun i ↦ if i = 0 then 3 / 4 else if i = 1 then 11 / 48 else 1 / 96
  let f : Fin 4 → Bool → ℝ := fun i x ↦ if x then p i else 1 - p i
  refine ⟨πΨ, f, ({3} : Set (Fin 4))ᶜ, fun _ ↦ by norm_num [πΨ],
    by norm_num [πΨ, Fin.sum_univ_four],
    fun θ x ↦ by fin_cases θ <;> cases x <;> norm_num [f, p],
    fun θ ↦ by cases θ; norm_num [f, Fintype.sum_bool], ?_⟩
  intro πPost μΨ μPost C
  have hm_true : priorPredictiveDensity Measure.count πΨ f true = 1 / 4 := by
    rw [priorPredictiveDensity_apply, integral_fintype Integrable.of_finite, Fin.sum_univ_four]
    simp only [πΨ, f, p, Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      ↓reduceIte]
    norm_num
  have hpost_eq : ∀ i : Fin 4, πPost i = p i := fun i ↦ by
    simp only [πPost, posteriorDensity_apply, hm_true, πΨ, f, ↓reduceIte]
    ring
  have hrb_eq : ∀ i : Fin 4, relativeBeliefRatio πΨ πPost i = 4 * p i := fun i ↦ by
    rw [relativeBeliefRatio_apply, hpost_eq i]
    dsimp only [πΨ]
    ring
  have hprob_prior : IsProbabilityMeasure μΨ := by
    refine isProbabilityMeasure_count_of_tsum_eq_one (fun _ ↦ by norm_num [πΨ]) ?_
    rw [tsum_fintype, Fin.sum_univ_four]
    norm_num [πΨ]
  have hprob_post : IsProbabilityMeasure μPost := by
    refine isProbabilityMeasure_count_of_tsum_eq_one
      (fun i ↦ by rw [hpost_eq i]; fin_cases i <;> norm_num [p]) ?_
    rw [tsum_fintype, Fin.sum_univ_four, hpost_eq 0, hpost_eq 1, hpost_eq 2, hpost_eq 3]
    norm_num [p]
  have hsing_prior : ∀ i : Fin 4, μΨ.real {i} = 1 / 4 := fun i ↦ by
    rw [measureReal_def, densityMeasure_apply _ _ (MeasurableSet.singleton i),
      lintegral_singleton, Measure.count_singleton, mul_one,
      ENNReal.toReal_ofReal (by norm_num [πΨ])]
  have hsing_post_0 : μPost.real {0} = 3 / 4 := by
    rw [measureReal_def, densityMeasure_apply _ _ (MeasurableSet.singleton 0),
      lintegral_singleton, Measure.count_singleton, mul_one, hpost_eq 0]
    norm_num [p]
  have hsing_post_3 : μPost.real {3} = 1 / 96 := by
    rw [measureReal_def, densityMeasure_apply _ _ (MeasurableSet.singleton 3),
      lintegral_singleton, Measure.count_singleton, mul_one, hpost_eq 3]
    norm_num [p]
  have hset_3 : {i : Fin 4 | 3 ≤ relativeBeliefRatio πΨ πPost i} = {0} := by
    ext i
    fin_cases i <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hrb_eq, p] <;>
      norm_num
  have h3_mem : (3 : ℝ) ∈ {c : ℝ | 3 / 4 ≤
      μPost.real {i : Fin 4 | c ≤ relativeBeliefRatio πΨ πPost i}} := by
    change 3 / 4 ≤ μPost.real {i : Fin 4 | 3 ≤ relativeBeliefRatio πΨ πPost i}
    rw [hset_3, hsing_post_0]
  have hub : ∀ c ∈ {c : ℝ | 3 / 4 ≤
      μPost.real {i : Fin 4 | c ≤ relativeBeliefRatio πΨ πPost i}}, c ≤ 3 := by
    intro c hc
    by_contra! hc_gt
    have hemp : {i : Fin 4 | c ≤ relativeBeliefRatio πΨ πPost i} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hrb_eq i]
      fin_cases i <;> dsimp only [p] <;> norm_num at hc_gt ⊢ <;> linarith
    change 3 / 4 ≤ μPost.real {i : Fin 4 | c ≤ relativeBeliefRatio πΨ πPost i} at hc
    rw [hemp, measureReal_empty] at hc
    linarith
  have hthresh : rbCredibleThreshold Measure.count πΨ πPost (3 / 4) = 3 := by
    rw [rbCredibleThreshold_def]
    exact le_antisymm (csSup_le ⟨3, h3_mem⟩ hub) (le_csSup ⟨3, hub⟩ h3_mem)
  have hC_eq : C = {0} := by
    change rbCredibleRegion Measure.count πΨ πPost (3 / 4) = {0}
    rw [rbCredibleRegion_def, hthresh, hset_3]
  have hC_prior : μΨ.real C = 1 / 4 := by rw [hC_eq, hsing_prior 0]
  have hC_post : μPost.real C = 3 / 4 := by rw [hC_eq, hsing_post_0]
  have hCc_prior : μΨ.real Cᶜ = 3 / 4 := by
    have h := measureReal_add_measureReal_compl (μ := μΨ) (hC_eq ▸ MeasurableSet.singleton 0)
    rw [probReal_univ, hC_prior] at h; linarith
  have hCc_post : μPost.real Cᶜ = 1 / 4 := by
    have h := measureReal_add_measureReal_compl (μ := μPost) (hC_eq ▸ MeasurableSet.singleton 0)
    rw [probReal_univ, hC_post] at h; linarith
  let B : Set (Fin 4) := ({3} : Set (Fin 4))ᶜ
  have hBc_prior : μΨ.real Bᶜ = 1 / 4 := by rw [compl_compl]; exact hsing_prior 3
  have hBc_post : μPost.real Bᶜ = 1 / 96 := by rw [compl_compl]; exact hsing_post_3
  have hB_prior : μΨ.real B = 3 / 4 := by
    have h := measureReal_add_measureReal_compl (μ := μΨ)
      (MeasurableSet.singleton (3 : Fin 4)).compl
    rw [probReal_univ, hBc_prior] at h; linarith
  have hB_post : μPost.real B = 95 / 96 := by
    have h := measureReal_add_measureReal_compl (μ := μPost)
      (MeasurableSet.singleton (3 : Fin 4)).compl
    rw [probReal_univ, hBc_post] at h; linarith
  refine ⟨(MeasurableSet.singleton 3).compl, hC_post, hB_prior.trans hC_post.symm, ?_⟩
  rw [bayesFactor_apply, bayesFactor_apply, hC_post, hCc_prior, hCc_post, hC_prior,
    hB_post, hBc_prior, hBc_post, hB_prior]
  norm_num

end OptimalityProperties

end Papers.arxiv_2406_08732
