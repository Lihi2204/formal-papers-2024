module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_22703.Defs
public import Papers.arxiv_2410_22703.PermutationInvariance
public import Papers.arxiv_2410_22703.WeightPickandsCLT

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Papers.arxiv_2410_22703.HillApprox
import Papers.arxiv_2410_22703.OrderAlignment
import Papers.arxiv_2410_22703.PickandsApprox
import Papers.arxiv_2410_22703.PwmApprox
import Papers.arxiv_2410_22703.WeightHillCLT
import Papers.arxiv_2410_22703.WeightPwmCLT
import Papers.arxiv_2410_22703.WeightPwmUniformCLT
import Papers.arxiv_2410_22703.WeightSpacings
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Cdf

/-!
# Main Asymptotic Normality Theorems for Network Degree Tail Estimators

Formalizes the main theorems of Section 4 (`\label{sec:application}`) of Cirkovic, Wang, and Cline,
*"On tail inference in scale-free inhomogeneous random graphs"* (`arXiv:2410.22703`):

1. **Permutation invariance of degree order statistics and estimators**: via
   `TauCeti.orderStatistic_comp_perm` and Lemma 1 (`lem_perm_norrosReittu`, `lem_perm_chungLu`),
   every degree-based tail estimator has identical law under the ordered and unordered models.
2. **Theorem 2 (`\label{thm:hill}`)**: asymptotic normality of the degree-based Hill and Pickands
   estimators for both the Norros-Reittu (`α > 0`) and Chung-Lu (`α > 2`) models (ordered and
   unordered).
3. **Theorem 3 (`\label{thm:pwm_norm}`)**: bivariate asymptotic normality of the normalized
   degree-based probability-weighted moments (`I^{(1)}_D, I^{(2)}_D`) and delta-method asymptotic
   normality of the degree-based PWM estimator for both the Norros-Reittu and Chung-Lu models
   (`α > 2`, ordered and unordered).

## Main declarations

* `Papers.«arxiv-2410.22703».adjDegree_permuteAdj`,
  `Papers.«arxiv-2410.22703».decreasingOrderStat_adjDegree_permuteAdj`: vertex-permutation
  covariance of degrees and invariance of sorted degrees.
* `Papers.«arxiv-2410.22703».thm_hill_norrosReittu`, `Papers.«arxiv-2410.22703».thm_hill_chungLu`,
  `Papers.«arxiv-2410.22703».thm_hill_unordered_norrosReittu`,
  `Papers.«arxiv-2410.22703».thm_hill_unordered_chungLu`: Theorem 2 (`\label{thm:hill}`, Hill).
* `Papers.«arxiv-2410.22703».thm_pickands_norrosReittu`,
  `Papers.«arxiv-2410.22703».thm_pickands_chungLu`,
  `Papers.«arxiv-2410.22703».thm_pickands_unordered_norrosReittu`,
  `Papers.«arxiv-2410.22703».thm_pickands_unordered_chungLu`: Theorem 2 (`\label{thm:hill}`,
  Pickands).
* `Papers.«arxiv-2410.22703».pwmAsympVar_nonneg`,
  `Papers.«arxiv-2410.22703».thm_pwm_norm_norrosReittu`,
  `Papers.«arxiv-2410.22703».thm_pwm_norm_chungLu`,
  `Papers.«arxiv-2410.22703».thm_pwm_norm_unordered_norrosReittu`,
  `Papers.«arxiv-2410.22703».thm_pwm_norm_unordered_chungLu`: Theorem 3 (`\label{thm:pwm_norm}`).

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 4 `\label{sec:application}`, Theorem 2 `\label{thm:hill}`, Theorem 3 `\label{thm:pwm_norm}`,
and Section 6.6 `\label{sec:tail_approx}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22703

/-! ### 1. Permutation Invariance and Kernel Transfer Helpers -/

section PermutationAndTransfer

/-- Permuting vertex labels by `σ` permutes the degree vector accordingly:
`D_i(σ · A) = D_{σ(i)}(A)`. -/
theorem adjDegree_permuteAdj (n : ℕ) (σ : Equiv.Perm (Fin n)) (a : UpperTriIdx n → ℕ)
    (i : Fin n) :
    adjDegree n (permuteAdj n σ a) i = adjDegree n a (σ i) := by
  rw [adjDegree_apply, adjDegree_apply]
  simp_rw [permuteAdj_apply]
  have hterm (j : Fin n) :
      a (upperTriPair n (σ (upperTriPair n i j).1.1) (σ (upperTriPair n i j).1.2)) =
        a (upperTriPair n (σ i) (σ j)) := by
    rcases le_total i j with hij | hij
    · simp only [upperTriPair_apply, min_eq_left hij, max_eq_right hij]
    · rw [upperTriPair_comm n i j]
      simp only [upperTriPair_apply, min_eq_left hij, max_eq_right hij, min_comm, max_comm]
  simp_rw [hterm]
  exact Equiv.sum_comp σ fun j ↦ a (upperTriPair n (σ i) j)

/-- Decreasing degree order statistics are invariant under vertex permutations. -/
theorem decreasingOrderStat_adjDegree_permuteAdj (n : ℕ) (σ : Equiv.Perm (Fin n))
    (a : UpperTriIdx n → ℕ) :
    decreasingOrderStat n (fun j ↦ (adjDegree n (permuteAdj n σ a) j : ℝ)) =
      decreasingOrderStat n (fun j ↦ (adjDegree n a j : ℝ)) := by
  funext k
  simp only [decreasingOrderStat_apply]
  have hfn : (fun j : Fin n ↦ (adjDegree n (permuteAdj n σ a) j : ℝ)) =
      (fun j : Fin n ↦ (adjDegree n a j : ℝ)) ∘ σ := by
    funext j; exact congrArg Nat.cast (adjDegree_permuteAdj n σ a j)
  rw [hfn]
  exact TauCeti.orderStatistic_comp_perm k.rev _ σ

private lemma hillEstimatorSeq_eq (n k : ℕ) (x : Fin n → ℝ) :
    hillEstimatorSeq n k x =
      if hk : 1 < k ∧ k ≤ n then
        ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
          Real.log (decreasingOrderStat n x ⟨i.val, by omega⟩ /
            decreasingOrderStat n x ⟨k - 1, by omega⟩)
      else 0 :=
  rfl

private lemma pickandsEstimatorSeq_eq (n k : ℕ) (x : Fin n → ℝ) :
    pickandsEstimatorSeq n k x =
      if hk : 0 < k ∧ 4 * k ≤ n then
        (Real.log 2)⁻¹ * Real.log
          ((decreasingOrderStat n x ⟨k - 1, by omega⟩ -
              decreasingOrderStat n x ⟨2 * k - 1, by omega⟩) /
            (decreasingOrderStat n x ⟨2 * k - 1, by omega⟩ -
              decreasingOrderStat n x ⟨4 * k - 1, by omega⟩))
      else 0 :=
  rfl

private lemma pwmMomentSeq_eq (n q k : ℕ) (x : Fin n → ℝ) :
    pwmMomentSeq n q k x =
      if hk : 1 < k ∧ k ≤ n then
        ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
          (((i.val + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (q - 1) *
            (decreasingOrderStat n x ⟨i.val, by omega⟩ -
              decreasingOrderStat n x ⟨k - 1, by omega⟩)
      else 0 :=
  rfl

private lemma pwmEstimatorSeq_eq (n k : ℕ) (x : Fin n → ℝ) :
    pwmEstimatorSeq n k x =
      let i1 := pwmMomentSeq n 1 k x
      let i2 := pwmMomentSeq n 2 k x
      if i1 - 2 * i2 = 0 then 0 else (i1 - 4 * i2) / (i1 - 2 * i2) :=
  rfl

/-- Degree-based Hill estimator invariance under vertex permutations. -/
theorem hillEstimatorSeq_adjDegree_permuteAdj (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (a : UpperTriIdx n → ℕ) :
    hillEstimatorSeq n k (fun j ↦ (adjDegree n (permuteAdj n σ a) j : ℝ)) =
      hillEstimatorSeq n k (fun j ↦ (adjDegree n a j : ℝ)) := by
  rw [hillEstimatorSeq_eq, hillEstimatorSeq_eq, decreasingOrderStat_adjDegree_permuteAdj n σ a]

/-- Degree-based Pickands estimator invariance under vertex permutations. -/
theorem pickandsEstimatorSeq_adjDegree_permuteAdj (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (a : UpperTriIdx n → ℕ) :
    pickandsEstimatorSeq n k (fun j ↦ (adjDegree n (permuteAdj n σ a) j : ℝ)) =
      pickandsEstimatorSeq n k (fun j ↦ (adjDegree n a j : ℝ)) := by
  rw [pickandsEstimatorSeq_eq, pickandsEstimatorSeq_eq,
    decreasingOrderStat_adjDegree_permuteAdj n σ a]

/-- Degree-based PWM moment invariance under vertex permutations. -/
theorem pwmMomentSeq_adjDegree_permuteAdj (n q k : ℕ) (σ : Equiv.Perm (Fin n))
    (a : UpperTriIdx n → ℕ) :
    pwmMomentSeq n q k (fun j ↦ (adjDegree n (permuteAdj n σ a) j : ℝ)) =
      pwmMomentSeq n q k (fun j ↦ (adjDegree n a j : ℝ)) := by
  rw [pwmMomentSeq_eq, pwmMomentSeq_eq, decreasingOrderStat_adjDegree_permuteAdj n σ a]

/-- Degree-based PWM estimator invariance under vertex permutations. -/
theorem pwmEstimatorSeq_adjDegree_permuteAdj (n k : ℕ) (σ : Equiv.Perm (Fin n))
    (a : UpperTriIdx n → ℕ) :
    pwmEstimatorSeq n k (fun j ↦ (adjDegree n (permuteAdj n σ a) j : ℝ)) =
      pwmEstimatorSeq n k (fun j ↦ (adjDegree n a j : ℝ)) := by
  rw [pwmEstimatorSeq_eq, pwmEstimatorSeq_eq, pwmMomentSeq_adjDegree_permuteAdj n 1 k σ a,
    pwmMomentSeq_adjDegree_permuteAdj n 2 k σ a]

private lemma measurable_adjDegreeVec (n : ℕ) :
    Measurable (fun a : UpperTriIdx n → ℕ ↦ fun j : Fin n ↦ (adjDegree n a j : ℝ)) := by
  refine measurable_pi_iff.mpr fun j ↦ measurable_from_top.comp ?_
  simp_rw [adjDegree_apply]
  exact Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_pi_apply _

private lemma measurable_hillEstimatorSeq (n k : ℕ) :
    Measurable (hillEstimatorSeq n k) := by
  rw [show hillEstimatorSeq n k = fun x ↦
      if hk : 1 < k ∧ k ≤ n then
        ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
          Real.log (decreasingOrderStat n x ⟨i.val, by omega⟩ /
            decreasingOrderStat n x ⟨k - 1, by omega⟩)
      else 0 from funext fun x ↦ hillEstimatorSeq_eq n k x]
  split_ifs with hk
  · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Real.measurable_log.comp ((measurable_decreasingOrderStat n _).div
        (measurable_decreasingOrderStat n _)))
  · exact measurable_const

private lemma measurable_pickandsEstimatorSeq (n k : ℕ) :
    Measurable (pickandsEstimatorSeq n k) := by
  rw [show pickandsEstimatorSeq n k = fun x ↦
      if hk : 0 < k ∧ 4 * k ≤ n then
        (Real.log 2)⁻¹ * Real.log
          ((decreasingOrderStat n x ⟨k - 1, by omega⟩ -
              decreasingOrderStat n x ⟨2 * k - 1, by omega⟩) /
            (decreasingOrderStat n x ⟨2 * k - 1, by omega⟩ -
              decreasingOrderStat n x ⟨4 * k - 1, by omega⟩))
      else 0 from funext fun x ↦ pickandsEstimatorSeq_eq n k x]
  split_ifs with hk
  · exact measurable_const.mul (Real.measurable_log.comp
      (((measurable_decreasingOrderStat n _).sub (measurable_decreasingOrderStat n _)).div
        ((measurable_decreasingOrderStat n _).sub (measurable_decreasingOrderStat n _))))
  · exact measurable_const

private lemma measurable_pwmMomentSeq (n q k : ℕ) :
    Measurable (pwmMomentSeq n q k) := by
  rw [show pwmMomentSeq n q k = fun x ↦
      if hk : 1 < k ∧ k ≤ n then
        ((k - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (k - 1),
          (((i.val + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ (q - 1) *
            (decreasingOrderStat n x ⟨i.val, by omega⟩ -
              decreasingOrderStat n x ⟨k - 1, by omega⟩)
      else 0 from funext fun x ↦ pwmMomentSeq_eq n q k x]
  split_ifs with hk
  · exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_decreasingOrderStat n _).sub
        (measurable_decreasingOrderStat n _)))
  · exact measurable_const

private lemma measurable_pwmEstimatorSeq (n k : ℕ) :
    Measurable (pwmEstimatorSeq n k) := by
  rw [show pwmEstimatorSeq n k = fun x ↦
      let i1 := pwmMomentSeq n 1 k x
      let i2 := pwmMomentSeq n 2 k x
      if i1 - 2 * i2 = 0 then 0 else (i1 - 4 * i2) / (i1 - 2 * i2) from
    funext fun x ↦ pwmEstimatorSeq_eq n k x]
  have h1 := measurable_pwmMomentSeq n 1 k
  have h2 := measurable_pwmMomentSeq n 2 k
  refine Measurable.ite (measurableSet_eq_fun (h1.sub (measurable_const.mul h2)) measurable_const)
    measurable_const ((h1.sub (measurable_const.mul h2)).div (h1.sub (measurable_const.mul h2)))

private lemma tendstoInDistribution_ordered_fst {E Ω' : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (κ : ∀ n, ProbabilityTheory.Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ))
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)] {g : (n : ℕ) → (Fin n → ℝ) → E}
    (hg : ∀ n, Measurable (g n)) {Z : Ω' → E}
    (hdist : TendstoInDistribution g atTop Z (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) P') :
    TendstoInDistribution (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦ g n p.1)
      atTop Z (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n) P' := by
  refine ⟨fun n ↦ ((hg n).comp measurable_fst).aemeasurable, hdist.aemeasurable_limit, ?_⟩
  refine hdist.tendsto.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.pi fun _ : Fin n ↦ μ).map (g n) =
    ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).map (g n ∘ Prod.fst)
  rw [← Measure.map_map (hg n) measurable_fst]
  change (Measure.pi fun _ : Fin n ↦ μ).map (g n) =
    ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).fst.map (g n)
  rw [Measure.fst_compProd]

private lemma tendstoInDistribution_unordered_of_ordered {E Ω' : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {Q_ord Q_unord : (n : ℕ) → Measure ((Fin n → ℝ) × (UpperTriIdx n → ℕ))}
    [∀ n, IsProbabilityMeasure (Q_ord n)] [∀ n, IsProbabilityMeasure (Q_unord n)]
    (hperm : ∀ n, ((uniformPermMeasure n).prod (Q_ord n)).map
        (fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
          permuteAdj n p.1 p.2.2) =
      (Q_unord n).map Prod.snd)
    {g : (n : ℕ) → (UpperTriIdx n → ℕ) → E} (hg : ∀ n, Measurable (g n))
    (hinv : ∀ n σ a, g n (permuteAdj n σ a) = g n a) {Z : Ω' → E}
    (hord : TendstoInDistribution (fun n p ↦ g n p.2) atTop Z Q_ord P') :
    TendstoInDistribution (fun n p ↦ g n p.2) atTop Z Q_unord P' := by
  refine ⟨fun n ↦ ((hg n).comp measurable_snd).aemeasurable, hord.aemeasurable_limit, ?_⟩
  refine hord.tendsto.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  let _ := instDiscreteMeasurableSpacePermFin n
  have hmeas_act : Measurable (fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
      permuteAdj n p.1 p.2.2) :=
    measurable_from_prod_countable_right
      fun σ ↦ (measurable_permuteAdj n σ).comp measurable_snd
  have hcomp_eq : (g n ∘ fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
      permuteAdj n p.1 p.2.2) = (g n ∘ Prod.snd) ∘ Prod.snd := by
    funext p; exact hinv n p.1 p.2.2
  change (Q_ord n).map (g n ∘ Prod.snd) = (Q_unord n).map (g n ∘ Prod.snd)
  calc (Q_ord n).map (g n ∘ Prod.snd)
      = (((uniformPermMeasure n).prod (Q_ord n)).map Prod.snd).map (g n ∘ Prod.snd) := by
          rw [Measure.map_snd_prod, measure_univ, one_smul]
    _ = ((uniformPermMeasure n).prod (Q_ord n)).map ((g n ∘ Prod.snd) ∘ Prod.snd) :=
          Measure.map_map ((hg n).comp measurable_snd) measurable_snd
    _ = (((uniformPermMeasure n).prod (Q_ord n)).map
          (fun p : Equiv.Perm (Fin n) × ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
            permuteAdj n p.1 p.2.2)).map (g n) := by
          rw [← hcomp_eq]; exact (Measure.map_map (hg n) hmeas_act).symm
    _ = ((Q_unord n).map Prod.snd).map (g n) := by rw [hperm n]
    _ = (Q_unord n).map (g n ∘ Prod.snd) := Measure.map_map (hg n) measurable_snd

end PermutationAndTransfer

/-! ### 2. Theorem 2: Degree-Based Hill and Pickands Estimators -/

section TheoremFour

private lemma tendsto_k_div_n_zero_of_rate {α : ℝ} (hα : 0 < α) {k : ℕ → ℕ}
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
    (tendsto_k_mul_log_div_n_zero_of_repel_rate hα hk_rate)
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hlog1
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hlog1 hα.le))
    (Nat.cast_nonneg _)

/-- **Theorem 2 (Hill, ordered Norros-Reittu, `\label{thm:hill}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 0`, lower quantile spacing (`\eqref{eq:Ulower}`), second-order regular
variation (`\eqref{eq:2rv}`), `k(n) → ∞`, `k(n) (log n)^α / n^{1/(4α + 1)} → 0`, and
`k(n) A(n / k(n)) → 0`, `√(k(n)) (γ̂^{Hill}_D(n) - γ) ⇒ N(0, τ^{Hill})`. -/
theorem thm_hill_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n : ℕ ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) := by
  have hW : TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) * (hillEstimatorSeq n (k n) p.1 - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) :=
    tendstoInDistribution_ordered_fst norrosReittuKernel
      (fun n ↦ measurable_const.mul ((measurable_hillEstimatorSeq n (k n)).sub measurable_const))
      (tendstoInDistribution_weightHill hpos hcont hrv h2rv hk_top
        (tendsto_k_div_n_zero_of_rate hrv.1 hk_rate) hkA)
  have hDm (n : ℕ) : AEMeasurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
      Real.sqrt (k n : ℝ) * (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      (orderedNorrosReittuMeasure μ n) :=
    (measurable_const.mul (((measurable_hillEstimatorSeq n (k n)).comp
      ((measurable_adjDegreeVec n).comp measurable_snd)).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW hDm fun ε hε ↦ ?_
  refine (lem_hill_approx_norrosReittu hpos hcont hrv hlow hk_top hk_rate hε).congr fun n ↦ ?_
  congr 1; ext p; simp only [Real.dist_eq, Set.mem_ofPred_eq]
  rw [show Real.sqrt (k n : ℝ) *
      (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹) -
      Real.sqrt (k n : ℝ) * (hillEstimatorSeq n (k n) p.1 - α⁻¹) =
      Real.sqrt (k n : ℝ) *
        (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          hillEstimatorSeq n (k n) p.1) by ring,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Theorem 2 (Hill, ordered Chung-Lu, `\label{thm:hill}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), second-order regular
variation (`\eqref{eq:2rv}`), `k(n) → ∞`, `k(n) (log n)^α / n^{1/(4α + 1)} → 0`, and
`k(n) A(n / k(n)) → 0`, `√(k(n)) (γ̂^{Hill}_D(n) - γ) ⇒ N(0, τ^{Hill})`. -/
theorem thm_hill_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) := by
  have hW : TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) * (hillEstimatorSeq n (k n) p.1 - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) :=
    tendstoInDistribution_ordered_fst chungLuKernel
      (fun n ↦ measurable_const.mul ((measurable_hillEstimatorSeq n (k n)).sub measurable_const))
      (tendstoInDistribution_weightHill hpos hcont hrv h2rv hk_top
        (tendsto_k_div_n_zero_of_rate hrv.1 hk_rate) hkA)
  have hDm (n : ℕ) : AEMeasurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
      Real.sqrt (k n : ℝ) * (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      (orderedChungLuMeasure μ n) :=
    (measurable_const.mul (((measurable_hillEstimatorSeq n (k n)).comp
      ((measurable_adjDegreeVec n).comp measurable_snd)).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW hDm fun ε hε ↦ ?_
  refine (lem_hill_approx_chungLu hpos hcont hα hrv hlow hk_top hk_rate hε).congr fun n ↦ ?_
  congr 1; ext p; simp only [Real.dist_eq, Set.mem_ofPred_eq]
  rw [show Real.sqrt (k n : ℝ) *
      (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹) -
      Real.sqrt (k n : ℝ) * (hillEstimatorSeq n (k n) p.1 - α⁻¹) =
      Real.sqrt (k n : ℝ) *
        (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          hillEstimatorSeq n (k n) p.1) by ring,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Theorem 2 (Hill, unordered Norros-Reittu, `\label{thm:hill}`)**: same asymptotic normality
for the unordered Norros-Reittu random graph model via Lemma 1 (`lem_perm_norrosReittu`). -/
theorem thm_hill_unordered_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ unorderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) := by
  have : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact tendstoInDistribution_unordered_of_ordered (fun n ↦ lem_perm_norrosReittu n μ)
    (fun n ↦ measurable_const.mul (((measurable_hillEstimatorSeq n (k n)).comp
      (measurable_adjDegreeVec n)).sub measurable_const))
    (fun n σ a ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply,
        hillEstimatorSeq_adjDegree_permuteAdj])
    (thm_hill_norrosReittu hpos hcont hrv hlow h2rv hk_top hk_rate hkA)

/-- **Theorem 2 (Hill, unordered Chung-Lu, `\label{thm:hill}`)**: same asymptotic normality for
the unordered Chung-Lu random graph model (`α > 2`) via Lemma 1 (`lem_perm_chungLu`). -/
theorem thm_hill_unordered_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (hillEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ unorderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (hillAsympVar α⁻¹) (sq_nonneg α⁻¹))) := by
  have : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact tendstoInDistribution_unordered_of_ordered (fun n ↦ lem_perm_chungLu n μ)
    (fun n ↦ measurable_const.mul (((measurable_hillEstimatorSeq n (k n)).comp
      (measurable_adjDegreeVec n)).sub measurable_const))
    (fun n σ a ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply,
        hillEstimatorSeq_adjDegree_permuteAdj])
    (thm_hill_chungLu hpos hcont hα hrv hlow h2rv hk_top hk_rate hkA)

/-- **Theorem 2 (Pickands, ordered Norros-Reittu, `\label{thm:hill}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 0`, lower quantile spacing (`\eqref{eq:Ulower}`), second-order regular
variation (`\eqref{eq:2rv}`), `k(n) → ∞`, `k(n) (log n)^α / n^{1/(4α + 1)} → 0`, and
`k(n) A(n / k(n)) → 0`, `√(k(n)) (γ̂^{Pick}_D(n) - γ) ⇒ N(0, τ^{Pick})`. -/
theorem thm_pickands_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) := by
  have hW : TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) * (pickandsEstimatorSeq n (k n) p.1 - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) :=
    tendstoInDistribution_ordered_fst norrosReittuKernel
      (fun n ↦ measurable_const.mul ((measurable_pickandsEstimatorSeq n (k n)).sub
        measurable_const))
      (tendstoInDistribution_weightPickands hpos hcont hrv h2rv hk_top
        (tendsto_k_div_n_zero_of_rate hrv.1 hk_rate) hkA)
  have hDm (n : ℕ) : AEMeasurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
      Real.sqrt (k n : ℝ) * (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      (orderedNorrosReittuMeasure μ n) :=
    (measurable_const.mul (((measurable_pickandsEstimatorSeq n (k n)).comp
      ((measurable_adjDegreeVec n).comp measurable_snd)).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW hDm fun ε hε ↦ ?_
  refine (lem_pickands_approx_norrosReittu hpos hcont hrv hlow hk_top hk_rate hε).congr fun n ↦ ?_
  congr 1; ext p; simp only [Real.dist_eq, Set.mem_ofPred_eq]
  rw [show Real.sqrt (k n : ℝ) *
      (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹) -
      Real.sqrt (k n : ℝ) * (pickandsEstimatorSeq n (k n) p.1 - α⁻¹) =
      Real.sqrt (k n : ℝ) *
        (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          pickandsEstimatorSeq n (k n) p.1) by ring,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Theorem 2 (Pickands, ordered Chung-Lu, `\label{thm:hill}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), second-order regular
variation (`\eqref{eq:2rv}`), `k(n) → ∞`, `k(n) (log n)^α / n^{1/(4α + 1)} → 0`, and
`k(n) A(n / k(n)) → 0`, `√(k(n)) (γ̂^{Pick}_D(n) - γ) ⇒ N(0, τ^{Pick})`. -/
theorem thm_pickands_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : μ (Set.Iic 0) = 0)
    (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) := by
  have hW : TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) * (pickandsEstimatorSeq n (k n) p.1 - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) :=
    tendstoInDistribution_ordered_fst chungLuKernel
      (fun n ↦ measurable_const.mul ((measurable_pickandsEstimatorSeq n (k n)).sub
        measurable_const))
      (tendstoInDistribution_weightPickands hpos hcont hrv h2rv hk_top
        (tendsto_k_div_n_zero_of_rate hrv.1 hk_rate) hkA)
  have hDm (n : ℕ) : AEMeasurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
      Real.sqrt (k n : ℝ) * (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      (orderedChungLuMeasure μ n) :=
    (measurable_const.mul (((measurable_pickandsEstimatorSeq n (k n)).comp
      ((measurable_adjDegreeVec n).comp measurable_snd)).sub measurable_const)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW hDm fun ε hε ↦ ?_
  refine (lem_pickands_approx_chungLu hpos hcont hα hrv hlow hk_top hk_rate hε).congr fun n ↦ ?_
  congr 1; ext p; simp only [Real.dist_eq, Set.mem_ofPred_eq]
  rw [show Real.sqrt (k n : ℝ) *
      (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹) -
      Real.sqrt (k n : ℝ) * (pickandsEstimatorSeq n (k n) p.1 - α⁻¹) =
      Real.sqrt (k n : ℝ) *
        (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          pickandsEstimatorSeq n (k n) p.1) by ring,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- **Theorem 2 (Pickands, unordered Norros-Reittu, `\label{thm:hill}`)**: same asymptotic
normality for the unordered Norros-Reittu random graph model via Lemma 1. -/
theorem thm_pickands_unordered_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ unorderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) := by
  have : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact tendstoInDistribution_unordered_of_ordered (fun n ↦ lem_perm_norrosReittu n μ)
    (fun n ↦ measurable_const.mul (((measurable_pickandsEstimatorSeq n (k n)).comp
      (measurable_adjDegreeVec n)).sub measurable_const))
    (fun n σ a ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply,
        pickandsEstimatorSeq_adjDegree_permuteAdj])
    (thm_pickands_norrosReittu hpos hcont hrv hlow h2rv hk_top hk_rate hkA)

/-- **Theorem 2 (Pickands, unordered Chung-Lu, `\label{thm:hill}`)**: same asymptotic normality
for the unordered Chung-Lu random graph model (`α > 2`) via Lemma 1. -/
theorem thm_pickands_unordered_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ unorderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pickandsAsympVar α⁻¹) (pickandsAsympVar_nonneg α⁻¹))) := by
  have : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact tendstoInDistribution_unordered_of_ordered (fun n ↦ lem_perm_chungLu n μ)
    (fun n ↦ measurable_const.mul (((measurable_pickandsEstimatorSeq n (k n)).comp
      (measurable_adjDegreeVec n)).sub measurable_const))
    (fun n σ a ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply,
        pickandsEstimatorSeq_adjDegree_permuteAdj])
    (thm_pickands_chungLu hpos hcont hα hrv hlow h2rv hk_top hk_rate hkA)

end TheoremFour

/-! ### 3. Theorem 3: Bivariate Degree PWM CLT and PWM Tail-Index Asymptotic Normality -/

section TheoremFive

/-- Nonnegativity of `pwmAsympVar γ` for `0 < γ < 1 / 2`. -/
theorem pwmAsympVar_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    0 ≤ pwmAsympVar γ := by
  have h1 : 0 < 1 - γ := by linarith
  have h2 : 0 ≤ 1 - γ + 2 * γ ^ 2 := by nlinarith [sq_nonneg γ]
  have h3 : 0 < 1 - 2 * γ := by linarith
  have h4 : 0 < 3 - 2 * γ := by linarith
  change 0 ≤ (1 - γ) * (2 - γ) ^ 2 * (1 - γ + 2 * γ ^ 2) / ((1 - 2 * γ) * (3 - 2 * γ))
  positivity

private noncomputable def pwmDegMomentPair (μ : Measure ℝ) (α : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (a : UpperTriIdx n → ℕ) : EuclideanSpace ℝ (Fin 2) :=
  let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
  let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n a j : ℝ)
  WithLp.toLp 2 ![pwmMomentSeq n 1 (k n) Dvec / a_n, pwmMomentSeq n 2 (k n) Dvec / a_n]

private noncomputable def pwmWeightMomentPair (μ : Measure ℝ) (α : ℝ) (k : ℕ → ℕ) (n : ℕ)
    (w : Fin n → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
  WithLp.toLp 2 ![pwmMomentSeq n 1 (k n) w / a_n, pwmMomentSeq n 2 (k n) w / a_n]

private noncomputable def pwmTheta (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 - γ)⁻¹, (2 * (2 - γ))⁻¹]

private noncomputable def pwmGrad (γ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 - γ) ^ 2 * (2 - γ), -2 * (1 - γ) * (2 - γ) ^ 2]

private noncomputable def pwmDeltaMap (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if z 0 - 2 * z 1 = 0 then 0 else (z 0 - 4 * z 1) / (z 0 - 2 * z 1)

private lemma measurable_pwmDegMomentPair (μ : Measure ℝ) (α : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    Measurable (pwmDegMomentPair μ α k n) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j
  · exact ((measurable_pwmMomentSeq n 1 (k n)).comp (measurable_adjDegreeVec n)).div_const _
  · exact ((measurable_pwmMomentSeq n 2 (k n)).comp (measurable_adjDegreeVec n)).div_const _

private lemma measurable_pwmWeightMomentPair (μ : Measure ℝ) (α : ℝ) (k : ℕ → ℕ) (n : ℕ) :
    Measurable (pwmWeightMomentPair μ α k n) := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j
  · exact (measurable_pwmMomentSeq n 1 (k n)).div_const _
  · exact (measurable_pwmMomentSeq n 2 (k n)).div_const _

private lemma measurable_pwmDeltaMap : Measurable pwmDeltaMap := by
  unfold pwmDeltaMap
  have hm0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hm1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  have hden : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - 2 * z 1) :=
    hm0.sub (measurable_const.mul hm1)
  have hnum : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - 4 * z 1) :=
    hm0.sub (measurable_const.mul hm1)
  exact Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const (hnum.div hden)

private lemma pwmDeltaMap_theta {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    pwmDeltaMap (pwmTheta γ) = γ := by
  have h1 : 1 - γ ≠ 0 := by linarith
  have h2 : 2 - γ ≠ 0 := by linarith
  have hden : (1 - γ)⁻¹ - 2 * (2 * (2 - γ))⁻¹ ≠ 0 := by
    rw [show (1 - γ)⁻¹ - 2 * (2 * (2 - γ))⁻¹ = ((1 - γ) * (2 - γ))⁻¹ by
      field_simp [h1, h2]; ring]
    exact inv_ne_zero (mul_ne_zero h1 h2)
  change (if (1 - γ)⁻¹ - 2 * (2 * (2 - γ))⁻¹ = 0 then 0 else
    ((1 - γ)⁻¹ - 4 * (2 * (2 - γ))⁻¹) / ((1 - γ)⁻¹ - 2 * (2 * (2 - γ))⁻¹)) = γ
  split_ifs with h0
  · exact absurd h0 hden
  · field_simp [h1, h2]; ring

private lemma pwmDeltaMap_momentPair_eq {n k : ℕ} {a_n : ℝ} (ha_ne : a_n ≠ 0) (x : Fin n → ℝ) :
    pwmDeltaMap (WithLp.toLp 2 ![pwmMomentSeq n 1 k x / a_n, pwmMomentSeq n 2 k x / a_n]) =
      pwmEstimatorSeq n k x := by
  rw [pwmEstimatorSeq_eq]
  change (if pwmMomentSeq n 1 k x / a_n - 2 * (pwmMomentSeq n 2 k x / a_n) = 0 then 0 else
      (pwmMomentSeq n 1 k x / a_n - 4 * (pwmMomentSeq n 2 k x / a_n)) /
        (pwmMomentSeq n 1 k x / a_n - 2 * (pwmMomentSeq n 2 k x / a_n))) =
    (if pwmMomentSeq n 1 k x - 2 * pwmMomentSeq n 2 k x = 0 then 0 else
      (pwmMomentSeq n 1 k x - 4 * pwmMomentSeq n 2 k x) /
        (pwmMomentSeq n 1 k x - 2 * pwmMomentSeq n 2 k x))
  have hfac : pwmMomentSeq n 1 k x / a_n - 2 * (pwmMomentSeq n 2 k x / a_n) =
      (pwmMomentSeq n 1 k x - 2 * pwmMomentSeq n 2 k x) / a_n := by ring
  by_cases h0 : pwmMomentSeq n 1 k x - 2 * pwmMomentSeq n 2 k x = 0
  · have hz : pwmMomentSeq n 1 k x / a_n - 2 * (pwmMomentSeq n 2 k x / a_n) = 0 := by
      rw [hfac, h0, zero_div]
    simp only [hz, h0, ↓reduceIte]
  · have hnz : pwmMomentSeq n 1 k x / a_n - 2 * (pwmMomentSeq n 2 k x / a_n) ≠ 0 := by
      rw [hfac]; exact div_ne_zero h0 ha_ne
    split_ifs with h_lhs
    · exact absurd h_lhs hnz
    · field_simp [ha_ne, h0, hnz]

private lemma hasFDerivAt_pwmDeltaMap {γ : ℝ} (hγ : γ < 1 / 2) :
    HasFDerivAt pwmDeltaMap (innerSL ℝ (pwmGrad γ)) (pwmTheta γ) := by
  have h1 : 1 - γ ≠ 0 := by linarith
  have h2 : 2 - γ ≠ 0 := by linarith
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let N : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ p0 z - 4 * p1 z
  let D : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ p0 z - 2 * p1 z
  have hp0_eval (z : EuclideanSpace ℝ (Fin 2)) : p0 z = z 0 := rfl
  have hp1_eval (z : EuclideanSpace ℝ (Fin 2)) : p1 z = z 1 := rfl
  have hN_fderiv : HasFDerivAt N (p0 - (4 : ℝ) • p1) (pwmTheta γ) :=
    (p0.hasFDerivAt (x := pwmTheta γ)).sub ((p1.hasFDerivAt (x := pwmTheta γ)).const_mul 4)
  have hD_fderiv : HasFDerivAt D (p0 - (2 : ℝ) • p1) (pwmTheta γ) :=
    (p0.hasFDerivAt (x := pwmTheta γ)).sub ((p1.hasFDerivAt (x := pwmTheta γ)).const_mul 2)
  have hN_val : N (pwmTheta γ) = γ / ((1 - γ) * (2 - γ)) := by
    dsimp only [N, pwmTheta]; simp only [hp0_eval, hp1_eval, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp [h1, h2]; ring
  have hD_val : D (pwmTheta γ) = ((1 - γ) * (2 - γ))⁻¹ := by
    dsimp only [D, pwmTheta]; simp only [hp0_eval, hp1_eval, Matrix.cons_val_zero,
      Matrix.cons_val_one]; field_simp [h1, h2]; ring
  have hD_ne : D (pwmTheta γ) ≠ 0 := by rw [hD_val]; exact inv_ne_zero (mul_ne_zero h1 h2)
  have hinv_fderiv : HasFDerivAt (fun z ↦ (D z)⁻¹)
      ((-(D (pwmTheta γ) ^ 2)⁻¹) • (p0 - (2 : ℝ) • p1)) (pwmTheta γ) :=
    (hasDerivAt_inv hD_ne).comp_hasFDerivAt (pwmTheta γ) hD_fderiv
  have hquot_fderiv : HasFDerivAt (fun z ↦ N z * (D z)⁻¹) (innerSL ℝ (pwmGrad γ)) (pwmTheta γ) := by
    refine (hN_fderiv.mul hinv_fderiv).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sub_apply, hp0_eval, hp1_eval, smul_eq_mul,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
      pwmGrad, Matrix.cons_val_zero, Matrix.cons_val_one, hN_val, hD_val]
    field_simp [h1, h2]; ring
  have hD_cont : Continuous D := p0.continuous.sub (continuous_const.mul p1.continuous)
  have hev_eq : pwmDeltaMap =ᶠ[𝓝 (pwmTheta γ)] fun z ↦ N z * (D z)⁻¹ := by
    filter_upwards [hD_cont.continuousAt.eventually_ne hD_ne] with z hz
    change (if D z = 0 then 0 else N z / D z) = N z * (D z)⁻¹
    split_ifs with h0
    · exact absurd h0 hz
    · exact div_eq_mul_inv _ _
  exact hquot_fderiv.congr_of_eventuallyEq hev_eq

private lemma pwmCovMatrix_eq (γ : ℝ) :
    pwmCovMatrix γ = Matrix.of fun i j ↦ pwmCovEntry γ (i.val + 1) (j.val + 1) :=
  rfl

private lemma pwmCovEntry_eq (γ : ℝ) (q r : ℕ) :
    pwmCovEntry γ q r =
      1 / ((q : ℝ) * ((q : ℝ) - γ) * (r : ℝ) * ((r : ℝ) - γ)) *
        ((q : ℝ) * (r : ℝ) / ((q : ℝ) + (r : ℝ) - 1 - 2 * γ) + γ ^ 2) :=
  rfl

private lemma pwmAsympVar_eq (γ : ℝ) :
    pwmAsympVar γ = (1 - γ) * (2 - γ) ^ 2 * (1 - γ + 2 * γ ^ 2) / ((1 - 2 * γ) * (3 - 2 * γ)) :=
  rfl

private lemma pwmGrad_quadForm {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1 / 2) :
    (pwmGrad γ).ofLp ⬝ᵥ (pwmCovMatrix γ).mulVec (pwmGrad γ).ofLp = pwmAsympVar γ := by
  have h1 : 1 - γ ≠ 0 := by linarith
  have h2 : 2 - γ ≠ 0 := by linarith
  have h12 : 1 - γ * 2 ≠ 0 := by linarith
  have h32 : 3 - γ * 2 ≠ 0 := by linarith
  have h22 : 2 - γ * 2 ≠ 0 := by linarith
  have hprod : 3 - γ * 8 + γ ^ 2 * 4 ≠ 0 := by
    rw [show 3 - γ * 8 + γ ^ 2 * 4 = (1 - γ * 2) * (3 - γ * 2) by ring]
    exact mul_ne_zero h12 h32
  rw [pwmCovMatrix_eq, pwmAsympVar_eq]
  simp only [pwmGrad, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, pwmCovEntry_eq]
  norm_num
  field_simp [hγ0.ne', h1, h2, h12, h32, h22, hprod]; ring

private lemma tendstoInDistribution_pwmMoments_of_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A) {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    (κ : ∀ n, ProbabilityTheory.Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ))
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    (happrox : ∀ q {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n q (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n q (k n) p.1 /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) • (pwmDegMomentPair μ α k n p.2 - pwmTheta α⁻¹))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n)
      (multivariateGaussian 0 (pwmCovMatrix α⁻¹)) := by
  have hkn_zero := tendsto_k_div_n_zero_of_rate hrv.1 hk_rate
  have hW_vec := tendstoInDistribution_weightPwm hpos hcont hα hrv h2rv hk_top hkn_zero hkA
  have hW_fst : TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) • (pwmWeightMomentPair μ α k n p.1 - pwmTheta α⁻¹))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n)
      (multivariateGaussian 0 (pwmCovMatrix α⁻¹)) := by
    have hW_rw : (fun (n : ℕ) (w : Fin n → ℝ) ↦
          Real.sqrt (k n : ℝ) • (pwmWeightMomentPair μ α k n w - pwmTheta α⁻¹)) =
        fun (n : ℕ) (w : Fin n → ℝ) ↦
          let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
          WithLp.toLp 2
            ![Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) w / a_n - (1 - α⁻¹)⁻¹),
              Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) w / a_n - (2 * (2 - α⁻¹))⁻¹)] := by
      ext n w j; fin_cases j <;> rfl
    rw [← hW_rw] at hW_vec
    exact tendstoInDistribution_ordered_fst κ
      (fun n ↦ (Measurable.const_smul
        ((measurable_pwmWeightMomentPair μ α k n).sub measurable_const) (Real.sqrt (k n : ℝ))))
      hW_vec
  have hDm (n : ℕ) : AEMeasurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
      Real.sqrt (k n : ℝ) • (pwmDegMomentPair μ α k n p.2 - pwmTheta α⁻¹))
      ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n) :=
    (Measurable.const_smul
      (((measurable_pwmDegMomentPair μ α k n).comp measurable_snd).sub measurable_const)
      (Real.sqrt (k n : ℝ))).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hW_fst hDm fun ε hε ↦ ?_
  let P (n : ℕ) := (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n
  have ha1 := happrox 1 (half_pos hε)
  have ha2 := happrox 2 (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using ha1.add ha2)
  refine Eventually.of_forall fun n ↦ ?_
  have hsub : {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ε ≤
        dist (Real.sqrt (k n : ℝ) • (pwmDegMomentPair μ α k n p.2 - pwmTheta α⁻¹))
          (Real.sqrt (k n : ℝ) • (pwmWeightMomentPair μ α k n p.1 - pwmTheta α⁻¹))} ⊆
      {p | ε / 2 ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n 1 (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n 1 (k n) p.1 /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|} ∪
      {p | ε / 2 ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n 2 (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n 2 (k n) p.1 /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|} := fun p hp ↦ by
    dsimp only [Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
    set d₁ := Real.sqrt (k n : ℝ) *
      |pwmMomentSeq n 1 (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
          (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
        pwmMomentSeq n 1 (k n) p.1 /
          (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|
    set d₂ := Real.sqrt (k n : ℝ) *
      |pwmMomentSeq n 2 (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
          (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
        pwmMomentSeq n 2 (k n) p.1 /
          (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|
    have hdist_le : dist (Real.sqrt (k n : ℝ) • (pwmDegMomentPair μ α k n p.2 - pwmTheta α⁻¹))
        (Real.sqrt (k n : ℝ) • (pwmWeightMomentPair μ α k n p.1 - pwmTheta α⁻¹)) ≤ d₁ + d₂ := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      have hc0 : dist ((Real.sqrt (k n : ℝ) • (pwmDegMomentPair μ α k n p.2 - pwmTheta α⁻¹)) 0)
          ((Real.sqrt (k n : ℝ) • (pwmWeightMomentPair μ α k n p.1 - pwmTheta α⁻¹)) 0) = d₁ := by
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pwmDegMomentPair,
          pwmWeightMomentPair, Matrix.cons_val_zero, Real.dist_eq]
        rw [show Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
              (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) - pwmTheta α⁻¹ 0) -
            Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) p.1 /
              (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) - pwmTheta α⁻¹ 0) =
            Real.sqrt (k n : ℝ) *
              (pwmMomentSeq n 1 (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
                (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
                pwmMomentSeq n 1 (k n) p.1 /
                (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))) by ring,
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hc1 : dist ((Real.sqrt (k n : ℝ) • (pwmDegMomentPair μ α k n p.2 - pwmTheta α⁻¹)) 1)
          ((Real.sqrt (k n : ℝ) • (pwmWeightMomentPair μ α k n p.1 - pwmTheta α⁻¹)) 1) = d₂ := by
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, pwmDegMomentPair,
          pwmWeightMomentPair, Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
        rw [show Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
              (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) - pwmTheta α⁻¹ 1) -
            Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) p.1 /
              (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) - pwmTheta α⁻¹ 1) =
            Real.sqrt (k n : ℝ) *
              (pwmMomentSeq n 2 (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
                (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
                pwmMomentSeq n 2 (k n) p.1 /
                (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))) by ring,
          abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [hc0, hc1]
      have hd_sq : d₁ ^ 2 + d₂ ^ 2 ≤ (d₁ + d₂) ^ 2 := by
        rw [add_sq]; linarith [mul_nonneg (by positivity : 0 ≤ d₁) (by positivity : 0 ≤ d₂)]
      exact (Real.sqrt_le_sqrt hd_sq).trans_eq (Real.sqrt_sq (by positivity))
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
    linarith
  exact (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans (measureReal_union_le _ _)

private lemma thm_pwm_norm_of_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0))
    (κ : ∀ n, ProbabilityTheory.Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ))
    [∀ n, ProbabilityTheory.IsMarkovKernel (κ n)]
    (happrox : ∀ q {ε : ℝ}, 0 < ε → Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |pwmMomentSeq n q (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))) -
          pwmMomentSeq n q (k n) p.1 /
            (α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)))|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr hα |>.trans_eq (one_div 2).symm)))) := by
  have hγ0 : 0 < α⁻¹ := inv_pos.mpr (by linarith)
  have hγ : α⁻¹ < 1 / 2 := (inv_lt_inv₀ (by linarith) two_pos).mpr hα |>.trans_eq (one_div 2).symm
  have hS : (pwmCovMatrix α⁻¹).PosSemidef := posSemidef_pwmCovMatrix hγ0 hγ
  have hr_top : Tendsto (fun n : ℕ ↦ Real.sqrt (k n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_top)
  have hXZ := tendstoInDistribution_pwmMoments_of_kernel hpos hcont hα hrv h2rv hk_top hk_rate hkA
    κ happrox
  let P (n : ℕ) := (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n
  have hgY (n : ℕ) : AEMeasurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
      pwmDeltaMap (pwmDegMomentPair μ α k n p.2)) (P n) :=
    (measurable_pwmDeltaMap.comp ((measurable_pwmDegMomentPair μ α k n).comp
      measurable_snd)).aemeasurable
  let v_grad : ℝ≥0 := ⟨(pwmGrad α⁻¹).ofLp ⬝ᵥ (pwmCovMatrix α⁻¹).mulVec (pwmGrad α⁻¹).ofLp,
      hS.dotProduct_mulVec_nonneg (pwmGrad α⁻¹).ofLp⟩
  have hv_eq : v_grad = NNReal.mk (pwmAsympVar α⁻¹) (pwmAsympVar_nonneg hγ0 hγ) :=
    NNReal.coe_injective (pwmGrad_quadForm hγ0 hγ)
  have hW_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_grad)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹) (pwmAsympVar_nonneg hγ0 hγ))) :=
    hv_eq ▸ HasLaw.id
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    (P := P) (P' := multivariateGaussian 0 (pwmCovMatrix α⁻¹))
    (P'' := gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹) (pwmAsympVar_nonneg hγ0 hγ)))
    (Y := fun n p ↦ pwmDegMomentPair μ α k n p.2) (W := id)
    hS hr_top hXZ HasLaw.id hgY (hasFDerivAt_pwmDeltaMap hγ) hW_law
  have hkn_zero := tendsto_k_div_n_zero_of_rate hrv.1 hk_rate
  have htn_top := tendsto_div_atTop_of_div_tendsto_zero hk_top hkn_zero
  have hev_eq : ∀ᶠ n in atTop,
      (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        Real.sqrt (k n : ℝ) * (pwmDeltaMap (pwmDegMomentPair μ α k n p.2) -
          pwmDeltaMap (pwmTheta α⁻¹))) =ᵐ[P n]
      (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        Real.sqrt (k n : ℝ) *
          (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹)) := by
    filter_upwards [htn_top.eventually hrv.2.eventually_pos] with n hUn_pos
    refine Eventually.of_forall fun p ↦ ?_
    have ha_ne : α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ)) ≠ 0 :=
      (mul_pos hγ0 hUn_pos).ne'
    dsimp only [pwmDegMomentPair]
    rw [pwmDeltaMap_momentPair_eq ha_ne, pwmDeltaMap_theta hγ0 hγ]
  have hD_aem (n : ℕ) : AEMeasurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
      Real.sqrt (k n : ℝ) *
        (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹)) (P n) :=
    (measurable_const.mul (((measurable_pwmEstimatorSeq n (k n)).comp
      ((measurable_adjDegreeVec n).comp measurable_snd)).sub measurable_const)).aemeasurable
  exact hdelta.congr' hD_aem hev_eq EventuallyEq.rfl

/-- **Bivariate asymptotic normality of degree-based PWMs (ordered Norros-Reittu,
`\eqref{eq:pwms:norm}`)**: for `α > 2`, the normalized degree-based probability-weighted moments
`(I^{(1)}_D / a(n / k(n)), I^{(2)}_D / a(n / k(n)))` converge in distribution to the bivariate
Gaussian `N(0, pwmCovMatrix (1 / α))`. -/
theorem tendstoInDistribution_pwmMoments_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
        let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
        (WithLp.toLp 2
          ![Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) Dvec / a_n - (1 - α⁻¹)⁻¹),
            Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) Dvec / a_n - (2 * (2 - α⁻¹))⁻¹)] :
          EuclideanSpace ℝ (Fin 2)))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ orderedNorrosReittuMeasure μ n)
      (multivariateGaussian 0 (pwmCovMatrix α⁻¹)) := by
  have h := tendstoInDistribution_pwmMoments_of_kernel hpos hcont hα hrv h2rv hk_top hk_rate hkA
    norrosReittuKernel (fun q _ hε ↦ lem_pwm_approx_norrosReittu hpos hcont hα hrv hlow hk_top
      hk_rate q hε)
  have heq : (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) • (pwmDegMomentPair μ α k n p.2 - pwmTheta α⁻¹)) =
      fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
        let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
        (WithLp.toLp 2
          ![Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) Dvec / a_n - (1 - α⁻¹)⁻¹),
            Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) Dvec / a_n - (2 * (2 - α⁻¹))⁻¹)] :
          EuclideanSpace ℝ (Fin 2)) := by
    ext n p j; fin_cases j <;> rfl
  rw [heq] at h
  exact h

/-- **Bivariate asymptotic normality of degree-based PWMs (ordered Chung-Lu,
`\eqref{eq:pwms:norm}`)**: for `α > 2`, the normalized degree-based probability-weighted moments
`(I^{(1)}_D / a(n / k(n)), I^{(2)}_D / a(n / k(n)))` converge in distribution to the bivariate
Gaussian `N(0, pwmCovMatrix (1 / α))`. -/
theorem tendstoInDistribution_pwmMoments_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
        let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
        (WithLp.toLp 2
          ![Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) Dvec / a_n - (1 - α⁻¹)⁻¹),
            Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) Dvec / a_n - (2 * (2 - α⁻¹))⁻¹)] :
          EuclideanSpace ℝ (Fin 2)))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun n ↦ orderedChungLuMeasure μ n)
      (multivariateGaussian 0 (pwmCovMatrix α⁻¹)) := by
  have h := tendstoInDistribution_pwmMoments_of_kernel hpos hcont hα hrv h2rv hk_top hk_rate hkA
    chungLuKernel (fun q _ hε ↦ lem_pwm_approx_chungLu hpos hcont hα hrv hlow hk_top hk_rate q hε)
  have heq : (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) • (pwmDegMomentPair μ α k n p.2 - pwmTheta α⁻¹)) =
      fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        let a_n : ℝ := α⁻¹ * tailQuantile μ ((n : ℝ) / (k n : ℝ))
        let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
        (WithLp.toLp 2
          ![Real.sqrt (k n : ℝ) * (pwmMomentSeq n 1 (k n) Dvec / a_n - (1 - α⁻¹)⁻¹),
            Real.sqrt (k n : ℝ) * (pwmMomentSeq n 2 (k n) Dvec / a_n - (2 * (2 - α⁻¹))⁻¹)] :
          EuclideanSpace ℝ (Fin 2)) := by
    ext n p j; fin_cases j <;> rfl
  rw [heq] at h
  exact h

/-- **Theorem 3 (ordered Norros-Reittu, `\label{thm:pwm_norm}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), second-order regular
variation (`\eqref{eq:2rv}`), `k(n) → ∞`, `k(n) (log n)^α / n^{1/(4α + 1)} → 0`, and
`k(n) A(n / k(n)) → 0`, `√(k(n)) (γ̂^{PWM}_D(n) - γ) ⇒ N(0, τ^{PWM})`. -/
theorem thm_pwm_norm_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr hα |>.trans_eq (one_div 2).symm)))) :=
  thm_pwm_norm_of_kernel hpos hcont hα hrv h2rv hk_top hk_rate hkA norrosReittuKernel
    fun q _ hε ↦ lem_pwm_approx_norrosReittu hpos hcont hα hrv hlow hk_top hk_rate q hε

/-- **Theorem 3 (ordered Chung-Lu, `\label{thm:pwm_norm}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), second-order regular
variation (`\eqref{eq:2rv}`), `k(n) → ∞`, `k(n) (log n)^α / n^{1/(4α + 1)} → 0`, and
`k(n) A(n / k(n)) → 0`, `√(k(n)) (γ̂^{PWM}_D(n) - γ) ⇒ N(0, τ^{PWM})`. -/
theorem thm_pwm_norm_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ orderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr hα |>.trans_eq (one_div 2).symm)))) :=
  thm_pwm_norm_of_kernel hpos hcont hα hrv h2rv hk_top hk_rate hkA chungLuKernel
    fun q _ hε ↦ lem_pwm_approx_chungLu hpos hcont hα hrv hlow hk_top hk_rate q hε

/-- **Theorem 3 (unordered Norros-Reittu, `\label{thm:pwm_norm}`)**: same asymptotic normality
for the unordered Norros-Reittu random graph model (`α > 2`) via Lemma 1. -/
theorem thm_pwm_norm_unordered_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ unorderedNorrosReittuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr hα |>.trans_eq (one_div 2).symm)))) := by
  have : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact tendstoInDistribution_unordered_of_ordered (fun n ↦ lem_perm_norrosReittu n μ)
    (fun n ↦ measurable_const.mul (((measurable_pwmEstimatorSeq n (k n)).comp
      (measurable_adjDegreeVec n)).sub measurable_const))
    (fun n σ a ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply,
        pwmEstimatorSeq_adjDegree_permuteAdj])
    (thm_pwm_norm_norrosReittu hpos hcont hα hrv hlow h2rv hk_top hk_rate hkA)

/-- **Theorem 3 (unordered Chung-Lu, `\label{thm:pwm_norm}`)**: same asymptotic normality for the
unordered Chung-Lu random graph model (`α > 2`) via Lemma 1. -/
theorem thm_pwm_norm_unordered_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ ρ : ℝ} {A : ℝ → ℝ}
    (hα : 2 < α) (hrv : HasRegularlyVaryingTailQuantile μ α)
    (hlow : HasLowerQuantileSpacing μ α η t₀) (h2rv : HasSecondOrderRegularVariation μ α ρ A)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (hkA : Tendsto (fun n ↦ (k n : ℝ) * A ((n : ℝ) / (k n : ℝ))) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) (p : (Fin n → ℝ) × (UpperTriIdx n → ℕ)) ↦
        Real.sqrt (k n : ℝ) *
          (pwmEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) - α⁻¹))
      atTop (id : ℝ → ℝ) (fun n ↦ unorderedChungLuMeasure μ n)
      (gaussianReal 0 (NNReal.mk (pwmAsympVar α⁻¹)
        (pwmAsympVar_nonneg (inv_pos.mpr (by linarith))
          ((inv_lt_inv₀ (by linarith) two_pos).mpr hα |>.trans_eq (one_div 2).symm)))) := by
  have : NullSingletonClass μ := ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  exact tendstoInDistribution_unordered_of_ordered (fun n ↦ lem_perm_chungLu n μ)
    (fun n ↦ measurable_const.mul (((measurable_pwmEstimatorSeq n (k n)).comp
      (measurable_adjDegreeVec n)).sub measurable_const))
    (fun n σ a ↦ by
      simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply,
        pwmEstimatorSeq_adjDegree_permuteAdj])
    (thm_pwm_norm_chungLu hpos hcont hα hrv hlow h2rv hk_top hk_rate hkA)

end TheoremFive

end Papers.arxiv_2410_22703
