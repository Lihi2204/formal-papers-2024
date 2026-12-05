module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14764.SteinMethod
public import Papers.arxiv_2402_14764.StratifiedPermutation
public import Papers.arxiv_2402_14764.SteinCoupling
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Quantile
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile


/-!
# Imbens–Rosenbaum Stratified Randomization IV Statistic

Formalizes Section 4.1, Remark 4.2(1), and Appendix D of Purevdorj
Tuvaandorj's paper on the combinatorial central limit theorem for stratified randomization,
developed under standard Lean axioms:

1. **Scalar Combinatorial CLT for Stratified Randomization**: Lindeberg and Lyapunov central
   limit theorems (`tendstoInDistribution_stratifiedPermStat_of_lindeberg`,
   `tendstoInDistribution_stratifiedPermStat_of_lyapunov`) deduced from the finite-sample
   Stein coupling bound and Stein convergence criterion.
2. **Imbens–Rosenbaum Instrumental-Variable Statistic**: exact finite-sample mean
   (`integral_imbensRosenbaumStat`) and variance (`integral_imbensRosenbaumStat_sub_mean_sq`)
   identities allowing strata of size one, reduction to active strata of size at least two
   (`activeStrataIdx`), and asymptotic normality under fourth-moment
   (`imbensRosenbaumCLT_of_fourth_moment`) and maximum-bound (`imbensRosenbaumCLT_of_max_bound`)
   conditions as `(n - S) → ∞`.
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open Filter MeasureTheory ProbabilityTheory Set Finset WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology MatrixOrder
open scoped Papers.arxiv_2402_14764


/-- Discrete measurable space on `Equiv.Perm (Fin m)`. -/
local instance instMeasurableSpacePermFinImbens {m : ℕ} : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤

local instance instMeasurableSingletonClassPermFinImbens {m : ℕ} :
    MeasurableSingletonClass (Equiv.Perm (Fin m)) := ⟨fun _ ↦ trivial⟩

local instance instIsProbabilityMeasureChiSquaredImbens {k : ℕ} :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)

private lemma uniformOn_univ_singleton {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (x : α) :
    ProbabilityTheory.uniformOn (Set.univ : Set α) {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ x) h), Finset.card_univ]

private lemma uniformOn_univ_apply_finset {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (s : Finset α) :
    ProbabilityTheory.uniformOn (Set.univ : Set α) (s : Set α) =
      (Fintype.card α : ℝ≥0∞)⁻¹ * (s.card : ℝ≥0∞) := by
  classical
  rw [← Finset.coe_univ, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter,
    Finset.card_univ, ENNReal.div_eq_inv_mul, mul_comm]

/-! ### 1. Scalar Lindeberg and Lyapunov Combinatorial CLTs -/

/-- **Scalar Lindeberg combinatorial central limit theorem for stratified randomization**:
for doubly centered arrays `a r` with positive permutation variance and vanishing Lindeberg sum
`stratifiedLindebergSum (a r) ε → 0` for every `ε > 0`, the standardized statistic
`stratifiedPermStat (a r) π` converges in distribution to `ProbabilityTheory.gaussianReal 0 1`. -/
theorem tendstoInDistribution_stratifiedPermStat_of_lindeberg
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {a : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Fin (n r s) → ℝ}
    (hS : ∀ᶠ r in atTop, 1 ≤ S r) (hn : ∀ᶠ r in atTop, ∀ s, 2 ≤ n r s)
    (hcent : ∀ᶠ r in atTop, IsCenteredStratifiedArray (a r))
    (hσ : ∀ᶠ r in atTop, 0 < stratifiedArrayVar (a r))
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun r ↦ stratifiedLindebergSum (a r) ε) atTop (𝓝 0)) :
    TendstoInDistribution (fun r π ↦ stratifiedPermStat (a r) π) atTop (id : ℝ → ℝ)
      (fun r ↦ uniformStratifiedPermMeasure (n r)) (ProbabilityTheory.gaussianReal 0 1) := by
  refine tendstoInDistribution_of_stein (fun _ ↦ Measurable.aemeasurable .of_discrete) ?_
  rintro h ⟨M, hM⟩ ⟨L, hL⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hh_cont : Continuous h := hL.continuous
  have hC : ∀ y, |steinCentered h y| ≤ 2 * M := fun y ↦ by
    rw [steinCentered_def]
    have hmean_le : |steinMean h| ≤ M := by
      rw [steinMean_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint : Integrable (fun z ↦ ‖h z‖) (ProbabilityTheory.gaussianReal 0 1) :=
        (Integrable.of_bound hh_cont.aestronglyMeasurable M
          (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hM z)).norm
      exact (integral_mono hint (integrable_const M)
        fun z ↦ by simpa [Real.norm_eq_abs] using hM z).trans_eq (by simp)
    linarith [hM y, abs_sub (h y) (steinMean h)]
  have hg_deriv : ∀ x, HasDerivAt (steinSolution h) (deriv (steinSolution h) x) x := fun x ↦ by
    have hd := hasDerivAt_steinSolution hh_cont hM x; rwa [hd.deriv]
  rw [Metric.tendsto_nhds]; intro η hη
  let L' : ℝ := (steinDerivLipConst M L : ℝ)
  let ε : ℝ := η / (2 * (56 * L' + 1))
  have hε : 0 < ε := by positivity
  have hscale : Tendsto (fun r ↦ 384 * (2 * (2 * M)) * stratifiedLindebergSum (a r) ε)
      atTop (𝓝 0) := by simpa using (hlind ε hε).const_mul (384 * (2 * (2 * M)))
  filter_upwards [hS, hn, hcent, hσ, hscale.eventually (gt_mem_nhds (half_pos hη))]
    with r hrS hrn hrcent hrσ hrlind
  have hb := stein_coupling_bound hrS hrn hrcent hrσ hg_deriv
    (by positivity : (0 : ℝ) ≤ 2 * (2 * M)) (NNReal.coe_nonneg _) hε
    (abs_deriv_steinSolution_le hh_cont hC) fun x y ↦ by
      simpa only [Real.dist_eq] using (lipschitzWith_deriv_steinSolution hM hL).dist_le_mul x y
  have h56 : 56 * L' * ε < η / 2 := by
    have hlt : 56 * L' / (56 * L' + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc 56 * L' * ε = (56 * L' / (56 * L' + 1)) * (η / 2) := by dsimp only [ε]; field_simp
      _ < 1 * (η / 2) := mul_lt_mul_of_pos_right hlt (half_pos hη)
      _ = η / 2 := one_mul _
  rw [Real.dist_eq, sub_zero]; linarith

private lemma stratifiedLindebergSum_nonneg {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 1 ≤ n s)
    (a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ) (ε : ℝ) :
    0 ≤ stratifiedLindebergSum a ε := by
  rw [stratifiedLindebergSum_def, stratifiedArrayVar_def]
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun s _ ↦
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (Nat.one_le_cast.mpr (hn s))))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (Finset.sum_nonneg fun s _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (n s)))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))

private lemma stratifiedLindebergSum_le_lyapunov {S : ℕ} {n : Fin S → ℕ}
    {a : (s : Fin S) → Fin (n s) → Fin (n s) → ℝ} (hσ : 0 < stratifiedArrayVar a)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    stratifiedLindebergSum a ε ≤
      ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-(2 + δ) / 2) *
        ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ) := by
  have hσ_pos : 0 < Real.sqrt (stratifiedArrayVar a) := Real.sqrt_pos.mpr hσ
  rw [stratifiedLindebergSum_def]
  have hterm : ∀ s i j,
      (if ε < (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j| then (a s i j) ^ 2 else 0) ≤
        ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-δ / 2) * |a s i j| ^ (2 + δ) := by
    intro s i j; split_ifs with hgt
    · have ha_pos : 0 < |a s i j| := by
        by_contra h0; rw [le_antisymm (not_lt.mp h0) (abs_nonneg _), mul_zero] at hgt; linarith
      have hratio : 1 ≤ ε⁻¹ * (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j| := by
        rw [mul_assoc, ← div_eq_inv_mul, one_le_div hε]; exact hgt.le
      have hrpow_split : (ε⁻¹ * (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j|) ^ δ =
          ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-δ / 2) * |a s i j| ^ δ := by
        rw [Real.mul_rpow (by positivity) (abs_nonneg _),
          Real.mul_rpow (inv_nonneg.mpr hε.le) (inv_nonneg.mpr hσ_pos.le)]
        congr 2; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hσ.le, ← Real.rpow_mul hσ.le]; congr 1; ring
      have h1_le : (1 : ℝ) ≤ ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-δ / 2) * |a s i j| ^ δ :=
        hrpow_split ▸ Real.one_le_rpow hratio hδ.le
      rw [← sq_abs, ← Real.rpow_two, Real.rpow_add ha_pos 2 δ]
      calc |a s i j| ^ (2 : ℝ) = |a s i j| ^ (2 : ℝ) * 1 := (mul_one _).symm
        _ ≤ |a s i j| ^ (2 : ℝ) *
              (ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-δ / 2) * |a s i j| ^ δ) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-δ / 2) *
              (|a s i j| ^ (2 : ℝ) * |a s i j| ^ δ) := by ring
    · positivity
  have hsum_le :
      (∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s),
        if ε < (Real.sqrt (stratifiedArrayVar a))⁻¹ * |a s i j| then (a s i j) ^ 2 else 0) ≤
      ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-δ / 2) *
        ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← mul_assoc, mul_comm (ε⁻¹ ^ δ * _), mul_assoc, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hterm s i j) (by positivity)
  calc _ ≤ (stratifiedArrayVar a)⁻¹ *
          (ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-δ / 2) *
            ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hσ.le)
    _ = ε⁻¹ ^ δ * (stratifiedArrayVar a) ^ (-(2 + δ) / 2) *
          ∑ s : Fin S, (n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s), |a s i j| ^ (2 + δ) := by
        rw [← Real.rpow_neg_one, ← mul_assoc, mul_left_comm _ (ε⁻¹ ^ δ),
          ← Real.rpow_add hσ, show (-1 : ℝ) + -δ / 2 = -(2 + δ) / 2 by ring]

/-- **Scalar Lyapunov combinatorial central limit theorem for stratified randomization**. -/
theorem tendstoInDistribution_stratifiedPermStat_of_lyapunov
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {a : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → Fin (n r s) → ℝ}
    (hS : ∀ᶠ r in atTop, 1 ≤ S r) (hn : ∀ᶠ r in atTop, ∀ s, 2 ≤ n r s)
    (hcent : ∀ᶠ r in atTop, IsCenteredStratifiedArray (a r))
    (hσ : ∀ᶠ r in atTop, 0 < stratifiedArrayVar (a r)) {δ : ℝ} (hδ : 0 < δ)
    (hlyap : Tendsto (fun r ↦ (stratifiedArrayVar (a r)) ^ (-(2 + δ) / 2) *
      ∑ s : Fin (S r), (n r s : ℝ)⁻¹ * ∑ i : Fin (n r s), ∑ j : Fin (n r s),
        |a r s i j| ^ (2 + δ)) atTop (𝓝 0)) :
    TendstoInDistribution (fun r π ↦ stratifiedPermStat (a r) π) atTop (id : ℝ → ℝ)
      (fun r ↦ uniformStratifiedPermMeasure (n r)) (ProbabilityTheory.gaussianReal 0 1) := by
  refine tendstoInDistribution_stratifiedPermStat_of_lindeberg hS hn hcent hσ fun ε hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlyap.const_mul (ε⁻¹ ^ δ))
    (by filter_upwards [hn] with r hrn
        exact stratifiedLindebergSum_nonneg (fun s ↦ le_trans (by decide) (hrn s)) (a r) ε) ?_
  filter_upwards [hσ] with r hr
  exact (stratifiedLindebergSum_le_lyapunov hr hδ hε).trans_eq (by
    rw [mul_assoc]; congr 2; congr 1; ring)

/-! ### 2. Imbens–Rosenbaum (2005) IV Statistic (Section 4.1 & Appendix D) -/

/-- Within-stratum arithmetic mean `q̄_s = n_s⁻¹ ∑_{i=1}^{n_s} q_{si}`. -/
noncomputable def stratumScoreMean {S : ℕ} {n : Fin S → ℕ}
    (q : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) : ℝ :=
  (n s : ℝ)⁻¹ * ∑ i : Fin (n s), q s i

/-- Definitional unfolding of `stratumScoreMean`. -/
theorem stratumScoreMean_def {S : ℕ} {n : Fin S → ℕ}
    (q : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) :
    stratumScoreMean q s = (n s : ℝ)⁻¹ * ∑ i : Fin (n s), q s i := rfl

/-- Within-stratum centered score `q̃_{si} = q_{si} - q̄_s`. -/
noncomputable def centeredStratumScore {S : ℕ} {n : Fin S → ℕ}
    (q : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) (i : Fin (n s)) : ℝ :=
  q s i - stratumScoreMean q s

/-- Definitional unfolding of `centeredStratumScore`. -/
theorem centeredStratumScore_def {S : ℕ} {n : Fin S → ℕ}
    (q : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) (i : Fin (n s)) :
    centeredStratumScore q s i = q s i - stratumScoreMean q s := rfl

theorem sum_centeredStratumScore {S : ℕ} {n : Fin S → ℕ}
    (q : (s : Fin S) → Fin (n s) → ℝ) {s : Fin S} (hns : 1 ≤ n s) :
    ∑ i : Fin (n s), centeredStratumScore q s i = 0 := by
  have hpos : (n s : ℝ) ≠ 0 := by exact_mod_cast (by omega : n s ≠ 0)
  simp only [centeredStratumScore_def, stratumScoreMean_def, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

theorem centeredStratumScore_eq_zero_of_eq_one {S : ℕ} {n : Fin S → ℕ}
    (q : (s : Fin S) → Fin (n s) → ℝ) {s : Fin S} (hns : n s = 1) (i : Fin (n s)) :
    centeredStratumScore q s i = 0 := by
  have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  have huniv : (Finset.univ : Finset (Fin (n s))) = {⟨0, by omega⟩} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Fin.ext (by omega)
  simp [centeredStratumScore_def, stratumScoreMean_def, hi0, huniv, hns]

/-- Imbens–Rosenbaum (2005) stratified randomization IV statistic
`T = ∑_{s=1}^S ∑_{i=1}^{n_s} q_{si} ρ_{s π(i)}` (Eq. 4.1). -/
noncomputable def imbensRosenbaumStat {S : ℕ} {n : Fin S → ℕ}
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) : ℝ :=
  ∑ s : Fin S, ∑ i : Fin (n s), q s i * ρ s (π s i)

/-- Definitional unfolding of `imbensRosenbaumStat`. -/
theorem imbensRosenbaumStat_def {S : ℕ} {n : Fin S → ℕ}
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) :
    imbensRosenbaumStat q ρ π = ∑ s : Fin S, ∑ i : Fin (n s), q s i * ρ s (π s i) := rfl

/-- Exact randomization expectation `μ = ∑_{s=1}^S n_s q̄_s ρ̄_s` of `imbensRosenbaumStat`
(Eq. 4.2). -/
noncomputable def imbensRosenbaumMean {S : ℕ} {n : Fin S → ℕ}
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) : ℝ :=
  ∑ s : Fin S, (n s : ℝ) * stratumScoreMean q s * stratumScoreMean ρ s

/-- Definitional unfolding of `imbensRosenbaumMean`. -/
theorem imbensRosenbaumMean_def {S : ℕ} {n : Fin S → ℕ}
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) :
    imbensRosenbaumMean q ρ =
      ∑ s : Fin S, (n s : ℝ) * stratumScoreMean q s * stratumScoreMean ρ s := rfl

/-- Exact randomization variance
`σ^2 = ∑_{s : n_s ≥ 2} (n_s - 1)⁻¹ (∑_i q̃_{si}^2) (∑_j ρ̃_{sj}^2)` (Eq. 4.3). -/
noncomputable def imbensRosenbaumVar {S : ℕ} {n : Fin S → ℕ}
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ 2 ≤ n s),
    ((n s : ℝ) - 1)⁻¹ * (∑ i : Fin (n s), (centeredStratumScore q s i) ^ 2) *
      (∑ j : Fin (n s), (centeredStratumScore ρ s j) ^ 2)

/-- Definitional unfolding of `imbensRosenbaumVar`. -/
theorem imbensRosenbaumVar_def {S : ℕ} {n : Fin S → ℕ}
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) :
    imbensRosenbaumVar q ρ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ 2 ≤ n s),
        ((n s : ℝ) - 1)⁻¹ * (∑ i : Fin (n s), (centeredStratumScore q s i) ^ 2) *
          (∑ j : Fin (n s), (centeredStratumScore ρ s j) ^ 2) := rfl

/-- Centering identity `T - μ = ∑_{s=1}^S ∑_{i=1}^{n_s} q̃_{si} ρ̃_{s π(i)}`. -/
theorem imbensRosenbaumStat_sub_mean {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 1 ≤ n s)
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) :
    imbensRosenbaumStat q ρ π - imbensRosenbaumMean q ρ =
      ∑ s : Fin S, ∑ i : Fin (n s),
        centeredStratumScore q s i * centeredStratumScore ρ s (π s i) := by
  rw [imbensRosenbaumStat_def, imbensRosenbaumMean_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hns : (n s : ℝ) ≠ 0 := by have := hn s; exact_mod_cast (by omega : n s ≠ 0)
  have hsum_q : ∑ i : Fin (n s), q s i = (n s : ℝ) * stratumScoreMean q s := by
    rw [stratumScoreMean_def]; field_simp
  have hsum_ρ : ∑ i : Fin (n s), ρ s (π s i) = (n s : ℝ) * stratumScoreMean ρ s := by
    rw [Equiv.sum_comp (π s) (ρ s), stratumScoreMean_def]; field_simp
  simp only [centeredStratumScore_def, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum_q, hsum_ρ]; ring

private lemma sum_perm_apply_eq {m : ℕ} (f : Fin m → ℝ) (i k : Fin m) :
    (∑ σ : Equiv.Perm (Fin m), f (σ i)) = ∑ σ : Equiv.Perm (Fin m), f (σ k) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i k))]; simp [Equiv.Perm.mul_apply]

private lemma sum_perm_apply_const {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) (i : Fin m) :
    (∑ σ : Equiv.Perm (Fin m), f (σ i)) =
      (m : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, f j := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have htot : (m : ℝ) * ∑ σ : Equiv.Perm (Fin m), f (σ i) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, f j := by
    calc (m : ℝ) * ∑ σ : Equiv.Perm (Fin m), f (σ i)
        = ∑ k : Fin m, ∑ σ : Equiv.Perm (Fin m), f (σ k) := by
            simp_rw [← sum_perm_apply_eq f i]
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ σ : Equiv.Perm (Fin m), ∑ j : Fin m, f j :=
            Finset.sum_comm.trans (Finset.sum_congr rfl fun σ _ ↦ Equiv.sum_comp σ f)
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, f j := by
            simp [Finset.sum_const, nsmul_eq_mul]
  field_simp; linarith

private lemma sum_perm_pair_eq {m : ℕ} (f : Fin m → Fin m → ℝ) {a b c d : Fin m}
    (hab : a ≠ b) (hcd : c ≠ d) :
    (∑ σ : Equiv.Perm (Fin m), f (σ a) (σ b)) = ∑ σ : Equiv.Perm (Fin m), f (σ c) (σ d) := by
  let b' := Equiv.swap a c b
  have hcb' : c ≠ b' := fun h ↦
    hab ((Equiv.swap a c).injective (by simpa [b', Equiv.swap_apply_right] using h))
  calc (∑ σ : Equiv.Perm (Fin m), f (σ a) (σ b))
      = ∑ σ : Equiv.Perm (Fin m), f (σ c) (σ b') := by
          rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap a c))]
          exact Finset.sum_congr rfl fun σ _ ↦ by simp [b', Equiv.Perm.mul_apply]
    _ = ∑ σ : Equiv.Perm (Fin m), f (σ c) (σ d) := by
          rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap b' d))]
          exact Finset.sum_congr rfl fun σ _ ↦ by
            dsimp only [Equiv.mulRight]
            simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcb' hcd,
              Equiv.swap_apply_left]

private lemma single_stratum_centered_mean_zero {m : ℕ} (v : Fin m → ℝ)
    (hv : ∑ j : Fin m, v j = 0) (i : Fin m) : ∑ σ : Equiv.Perm (Fin m), v (σ i) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact i.elim0
  · rw [sum_perm_apply_const (Nat.one_le_iff_ne_zero.mpr hm0) v i, hv, mul_zero]

private lemma single_stratum_centered_sq_sum {m : ℕ} (hm : 2 ≤ m) (u v : Fin m → ℝ)
    (hu : ∑ i : Fin m, u i = 0) (hv : ∑ j : Fin m, v j = 0) :
    (∑ σ : Equiv.Perm (Fin m), (∑ i : Fin m, u i * v (σ i)) ^ 2) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ((m : ℝ) - 1)⁻¹ *
        (∑ i : Fin m, u i ^ 2) * (∑ j : Fin m, v j ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hoff_perm : ∀ {i i' : Fin m}, i ≠ i' → (∑ σ : Equiv.Perm (Fin m), v (σ i) * v (σ i')) =
      -((m : ℝ) * ((m : ℝ) - 1))⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        ∑ j : Fin m, v j ^ 2 := by
    intro i i' hii'
    have hsum_off :
        (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, v a * v b) = -∑ j : Fin m, v j ^ 2 := by
      have h1 : ∀ a : Fin m, (∑ b ∈ Finset.univ.erase a, v a * v b) = -v a ^ 2 := fun a ↦ by
        rw [← Finset.mul_sum, show ∑ b ∈ Finset.univ.erase a, v b = -v a by
          have := hv; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at this; linarith]; ring
      simp_rw [h1, Finset.sum_neg_distrib]
    have htot : (m : ℝ) * ((m : ℝ) - 1) * ∑ σ : Equiv.Perm (Fin m), v (σ i) * v (σ i') =
        -(Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, v j ^ 2 := by
      calc (m : ℝ) * ((m : ℝ) - 1) * ∑ σ : Equiv.Perm (Fin m), v (σ i) * v (σ i')
          = ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
              ∑ σ : Equiv.Perm (Fin m), v (σ a) * v (σ b) := by
              rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦
                sum_perm_pair_eq (fun x y ↦ v x * v y) (Finset.ne_of_mem_erase hb).symm hii']
              simp [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm1_cast, mul_assoc]
        _ = ∑ σ : Equiv.Perm (Fin m), ∑ a : Fin m,
              ∑ b ∈ Finset.univ.erase a, v (σ a) * v (σ b) := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ σ : Equiv.Perm (Fin m), ∑ c : Fin m, ∑ d ∈ Finset.univ.erase c, v c * v d := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [← Equiv.sum_comp σ (fun c ↦ ∑ d ∈ Finset.univ.erase c, v c * v d)]
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_bij (fun b _ ↦ σ b)
                (fun b hb ↦ Finset.mem_erase.mpr
                  ⟨fun h ↦ Finset.ne_of_mem_erase hb (σ.injective h), Finset.mem_univ _⟩)
                (fun _ _ _ _ h ↦ σ.injective h)
                (fun d hd ↦ ⟨σ.symm d, Finset.mem_erase.mpr
                  ⟨fun h ↦ Finset.ne_of_mem_erase hd (by rw [← h, Equiv.apply_symm_apply]),
                    Finset.mem_univ _⟩, Equiv.apply_symm_apply _ _⟩) (fun _ _ ↦ rfl)
        _ = -(Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ j : Fin m, v j ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_off]; ring
    field_simp; linarith
  have hexp : ∀ σ : Equiv.Perm (Fin m), (∑ i : Fin m, u i * v (σ i)) ^ 2 =
      (∑ i : Fin m, u i ^ 2 * v (σ i) ^ 2) +
        ∑ i : Fin m, ∑ i' ∈ Finset.univ.erase i, (u i * u i') * (v (σ i) * v (σ i')) := fun σ ↦ by
    rw [sq, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_add_distrib
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hexp, Finset.sum_add_distrib]; rw [Finset.sum_comm]
  have h1 : (∑ i : Fin m, ∑ σ : Equiv.Perm (Fin m), u i ^ 2 * v (σ i) ^ 2) =
      (m : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        (∑ i : Fin m, u i ^ 2) * (∑ j : Fin m, v j ^ 2) := by
    simp_rw [← Finset.mul_sum, sum_perm_apply_const (by omega : 1 ≤ m) (fun j ↦ v j ^ 2),
      ← Finset.sum_mul]; ring
  have h2 : (∑ σ : Equiv.Perm (Fin m), ∑ i : Fin m, ∑ i' ∈ Finset.univ.erase i,
        (u i * u i') * (v (σ i) * v (σ i'))) =
      ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        (∑ i : Fin m, u i ^ 2) * (∑ j : Fin m, v j ^ 2) := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin m, (∑ σ : Equiv.Perm (Fin m), ∑ i' ∈ Finset.univ.erase i,
        (u i * u i') * (v (σ i) * v (σ i'))) =
        ((m : ℝ) * ((m : ℝ) - 1))⁻¹ * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          u i ^ 2 * (∑ j : Fin m, v j ^ 2) := fun i ↦ by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun i' hi' ↦ by rw [hoff_perm (Finset.ne_of_mem_erase hi').symm],
        ← Finset.sum_mul]
      have hu_off : ∑ i' ∈ Finset.univ.erase i, u i * u i' = -u i ^ 2 := by
        rw [← Finset.mul_sum, show ∑ i' ∈ Finset.univ.erase i, u i' = -u i by
          have := hu; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this; linarith]; ring
      rw [hu_off]; ring
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [h1, h2]
  have hcomb : (m : ℝ)⁻¹ + ((m : ℝ) * ((m : ℝ) - 1))⁻¹ = ((m : ℝ) - 1)⁻¹ := by field_simp; ring
  calc _ = ((m : ℝ)⁻¹ + ((m : ℝ) * ((m : ℝ) - 1))⁻¹) * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
            (∑ i : Fin m, u i ^ 2) * (∑ j : Fin m, v j ^ 2) := by ring
    _ = _ := by rw [hcomb]; ring

/-- Exact first moment of `imbensRosenbaumStat` under `uniformStratifiedPermMeasure n`
(Eq. 4.2). -/
theorem integral_imbensRosenbaumStat {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 1 ≤ n s)
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) :
    ∫ π, imbensRosenbaumStat q ρ π ∂(uniformStratifiedPermMeasure n) =
      imbensRosenbaumMean q ρ := by
  have hdiff : ∫ π, (imbensRosenbaumStat q ρ π - imbensRosenbaumMean q ρ)
      ∂(uniformStratifiedPermMeasure n) = 0 := by
    simp_rw [imbensRosenbaumStat_sub_mean hn]
    rw [integral_uniformStratifiedPermMeasure, Finset.sum_comm]
    suffices h0 : ∀ s : Fin S, ∑ π : StratifiedPerm n, ∑ i : Fin (n s),
        centeredStratumScore q s i * centeredStratumScore ρ s (π s i) = 0 by simp [h0]
    intro s; let e := Equiv.piSplitAt s (fun s' ↦ Equiv.Perm (Fin (n s')))
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun π' _ ↦ ?_
    simp_rw [show ∀ σ, (e.symm (σ, π')) s = σ from fun _ ↦ by simp [e]]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum,
        single_stratum_centered_mean_zero _ (sum_centeredStratumScore ρ (hn s)) i, mul_zero]
  rw [integral_sub .of_finite .of_finite, integral_const] at hdiff
  simpa [sub_eq_zero] using hdiff

/-- Exact second central moment of `imbensRosenbaumStat` under `uniformStratifiedPermMeasure n`
(Eq. 4.3), showing strata of size `1` contribute zero and strata of size `≥ 2` contribute
`(n_s - 1)⁻¹ (∑_i q̃_{si}^2) (∑_j ρ̃_{sj}^2)`. -/
theorem integral_imbensRosenbaumStat_sub_mean_sq {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 1 ≤ n s)
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) :
    ∫ π, (imbensRosenbaumStat q ρ π - imbensRosenbaumMean q ρ) ^ 2
        ∂(uniformStratifiedPermMeasure n) =
      imbensRosenbaumVar q ρ := by
  simp_rw [imbensRosenbaumStat_sub_mean hn]
  rw [integral_uniformStratifiedPermMeasure, imbensRosenbaumVar_def]
  set X : (s : Fin S) → Equiv.Perm (Fin (n s)) → ℝ :=
    fun s σ ↦ ∑ i : Fin (n s), centeredStratumScore q s i * centeredStratumScore ρ s (σ i)
  have hmean_s : ∀ s : Fin S, ∑ σ : Equiv.Perm (Fin (n s)), X s σ = 0 := fun s ↦ by
    dsimp only [X]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum,
        single_stratum_centered_mean_zero _ (sum_centeredStratumScore ρ (hn s)) i, mul_zero]
  have hsq_exp : ∀ π : StratifiedPerm n, (∑ s : Fin S, X s (π s)) ^ 2 =
      (∑ s : Fin S, X s (π s) ^ 2) +
        ∑ s : Fin S, ∑ s' ∈ Finset.univ.erase s, X s (π s) * X s' (π s') := fun π ↦ by
    rw [sq, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans Finset.sum_add_distrib
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]; congr 1; ring
  rw [Finset.sum_congr rfl fun π _ ↦ hsq_exp π, Finset.sum_add_distrib]
  have hcross : (∑ π : StratifiedPerm n, ∑ s : Fin S, ∑ s' ∈ Finset.univ.erase s,
      X s (π s) * X s' (π s')) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    let e := Equiv.piSplitAt s (fun t ↦ Equiv.Perm (Fin (n t)))
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun π' _ ↦ ?_
    simp_rw [show ∀ σ, (e.symm (σ, π')) s = σ from fun _ ↦ by simp [e],
      show ∀ σ, (e.symm (σ, π')) s' = π' ⟨s', Finset.ne_of_mem_erase hs'⟩ from
        fun _ ↦ by simp [e, Finset.ne_of_mem_erase hs'],
      ← Finset.sum_mul, hmean_s s, zero_mul]
  rw [hcross, add_zero, Finset.sum_comm, Finset.mul_sum]
  have hdiag : ∀ s : Fin S,
      (Fintype.card (StratifiedPerm n) : ℝ)⁻¹ * ∑ π : StratifiedPerm n, X s (π s) ^ 2 =
        if 2 ≤ n s then
          ((n s : ℝ) - 1)⁻¹ * (∑ i : Fin (n s), (centeredStratumScore q s i) ^ 2) *
            (∑ j : Fin (n s), (centeredStratumScore ρ s j) ^ 2)
        else 0 := by
    intro s; let e := Equiv.piSplitAt s (fun t ↦ Equiv.Perm (Fin (n t)))
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [show ∀ σ π', (e.symm (σ, π')) s = σ from fun _ _ ↦ by simp [e],
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    let crest := (Fintype.card ((t : {t : Fin S // t ≠ s}) → Equiv.Perm (Fin (n t.1))) : ℝ)
    have hcard_prod : (Fintype.card (StratifiedPerm n) : ℝ) =
        (Fintype.card (Equiv.Perm (Fin (n s))) : ℝ) * crest := by
      have hc := Fintype.card_congr e; rw [Fintype.card_prod] at hc
      dsimp only [crest]; exact_mod_cast hc
    have hrest_ne : crest ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hcard_prod]
    field_simp [hrest_ne]
    split_ifs with hs2
    · rw [single_stratum_centered_sq_sum hs2 _ _
        (sum_centeredStratumScore q (hn s)) (sum_centeredStratumScore ρ (hn s))]
      dsimp only [crest]; field_simp
    · have hs1 : n s = 1 := by have := hn s; omega
      simp [show ∀ σ, X s σ = 0 from fun σ ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [centeredStratumScore_eq_zero_of_eq_one q hs1 i]]
  simp_rw [hdiag, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Finset of strata with at least two units (`n_s ≥ 2`). -/
def activeStrataIdx {S : ℕ} (n : Fin S → ℕ) : Finset (Fin S) :=
  Finset.univ.filter (fun s ↦ 2 ≤ n s)

/-- Definitional unfolding of `activeStrataIdx`. -/
theorem activeStrataIdx_def {S : ℕ} (n : Fin S → ℕ) :
    activeStrataIdx n = Finset.univ.filter (fun s ↦ 2 ≤ n s) := rfl

private noncomputable def activeStratumEquiv {S : ℕ} (n : Fin S → ℕ) :
    Fin (activeStrataIdx n).card ≃ {s : Fin S // s ∈ activeStrataIdx n} :=
  (activeStrataIdx n).equivFin.symm

private noncomputable def activeSizes {S : ℕ} (n : Fin S → ℕ) :
    Fin (activeStrataIdx n).card → ℕ :=
  fun t ↦ n (activeStratumEquiv n t).1

private lemma two_le_activeSizes {S : ℕ} (n : Fin S → ℕ) (t : Fin (activeStrataIdx n).card) :
    2 ≤ activeSizes n t :=
  (Finset.mem_filter.mp (activeStratumEquiv n t).2).2

private lemma sum_activeStrata_real {S : ℕ} (n : Fin S → ℕ) (g : Fin S → ℝ) :
    (∑ t : Fin (activeStrataIdx n).card, g (activeStratumEquiv n t).1) =
      ∑ s ∈ activeStrataIdx n, g s := by
  rw [← Finset.sum_coe_sort (activeStrataIdx n)]
  exact Equiv.sum_comp (activeStratumEquiv n) (fun s : {s : Fin S // s ∈ activeStrataIdx n} ↦ g s.1)

private lemma sum_activeStrata_nat {S : ℕ} (n : Fin S → ℕ) (g : Fin S → ℕ) :
    (∑ t : Fin (activeStrataIdx n).card, g (activeStratumEquiv n t).1) =
      ∑ s ∈ activeStrataIdx n, g s := by
  rw [← Finset.sum_coe_sort (activeStrataIdx n)]
  exact Equiv.sum_comp (activeStratumEquiv n) (fun s : {s : Fin S // s ∈ activeStrataIdx n} ↦ g s.1)

private noncomputable def activeScores {S : ℕ} {n : Fin S → ℕ}
    (q : (s : Fin S) → Fin (n s) → ℝ) :
    (t : Fin (activeStrataIdx n).card) → Fin (activeSizes n t) → ℝ :=
  fun t i ↦ q (activeStratumEquiv n t).1 i

private noncomputable def restrictToActivePerm {S : ℕ} (n : Fin S → ℕ)
    (π : StratifiedPerm n) : StratifiedPerm (activeSizes n) :=
  fun t ↦ π (activeStratumEquiv n t).1

private lemma map_restrictToActivePerm_uniform {S : ℕ} (n : Fin S → ℕ) :
    (uniformStratifiedPermMeasure n).map (restrictToActivePerm n) =
      uniformStratifiedPermMeasure (activeSizes n) := by
  let A := activeStrataIdx n
  let P_act := (s : {s : Fin S // s ∈ A}) → Equiv.Perm (Fin (n s.1))
  let P_inact := (s : {s : Fin S // s ∉ A}) → Equiv.Perm (Fin (n s.1))
  let e_split : StratifiedPerm n ≃ P_act × P_inact :=
    { toFun := fun π ↦ (fun s ↦ π s.1, fun s ↦ π s.1)
      invFun := fun p s ↦ if hs : s ∈ A then p.1 ⟨s, hs⟩ else p.2 ⟨s, hs⟩
      left_inv := fun π ↦ by ext s i; by_cases hs : s ∈ A <;> simp [hs]
      right_inv := fun p ↦ by ext ⟨s, hs⟩ i <;> simp [hs] }
  let e_reidx : P_act ≃ StratifiedPerm (activeSizes n) :=
    (Equiv.piCongrLeft (fun s : {s : Fin S // s ∈ A} ↦ Equiv.Perm (Fin (n s.1)))
      (activeStratumEquiv n)).symm
  have hcomp : restrictToActivePerm n = e_reidx ∘ Prod.fst ∘ e_split := by ext π t i; rfl
  refine Measure.ext_of_singleton fun ρ ↦ ?_
  rw [Measure.map_apply .of_discrete (measurableSet_singleton ρ),
    uniformStratifiedPermMeasure_def, uniformStratifiedPermMeasure_def, uniformOn_univ_singleton]
  have hpre : (restrictToActivePerm n) ⁻¹' {ρ} =
      e_split.symm '' ({e_reidx.symm ρ} ×ˢ Set.univ) := by
    ext π; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, Set.mem_prod,
      Set.mem_univ, and_true, hcomp, Function.comp_apply]
    refine ⟨fun h ↦ ⟨(e_reidx.symm ρ, (e_split π).2), Set.mem_singleton _, ?_⟩,
      by rintro ⟨⟨a, b⟩, rfl, rfl⟩; simp⟩
    rw [(e_reidx.eq_symm_apply.mpr h).symm, Prod.mk.eta, e_split.symm_apply_apply]
  have hcard_im :
      ((e_split.symm '' ({e_reidx.symm ρ} ×ˢ (Set.univ : Set P_inact))).toFinset.card : ℝ≥0∞) =
        (Fintype.card P_inact : ℝ≥0∞) := by
    have hset : (e_split.symm '' ({e_reidx.symm ρ} ×ˢ (Set.univ : Set P_inact))).toFinset =
        Finset.univ.image (fun b : P_inact ↦ e_split.symm (e_reidx.symm ρ, b)) := by ext π; simp
    rw [hset, Finset.card_image_of_injective _ fun _ _ h ↦
      (Prod.mk.inj (e_split.symm.injective h)).2, Finset.card_univ]
  have hcard_tot' : (Fintype.card (StratifiedPerm n) : ℝ≥0∞) =
      (Fintype.card (StratifiedPerm (activeSizes n)) : ℝ≥0∞) * (Fintype.card P_inact : ℝ≥0∞) := by
    exact_mod_cast (Fintype.card_congr e_split).trans
      ((Fintype.card_prod P_act P_inact).trans (by rw [Fintype.card_congr e_reidx]))
  rw [hpre, ← Set.coe_toFinset (e_split.symm '' ({e_reidx.symm ρ} ×ˢ Set.univ)),
    uniformOn_univ_apply_finset, hcard_im, hcard_tot',
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one]

private lemma imbensRosenbaumStat_sub_mean_active {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 1 ≤ n s)
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) :
    imbensRosenbaumStat q ρ π - imbensRosenbaumMean q ρ =
      imbensRosenbaumStat (activeScores q) (activeScores ρ) (restrictToActivePerm n π) -
        imbensRosenbaumMean (activeScores q) (activeScores ρ) := by
  rw [imbensRosenbaumStat_sub_mean hn,
    imbensRosenbaumStat_sub_mean fun t ↦ le_trans (by decide) (two_le_activeSizes n t)]
  have hsplit : (∑ s : Fin S, ∑ i : Fin (n s),
      centeredStratumScore q s i * centeredStratumScore ρ s (π s i)) =
      ∑ s ∈ activeStrataIdx n, ∑ i : Fin (n s),
        centeredStratumScore q s i * centeredStratumScore ρ s (π s i) := by
    rw [activeStrataIdx_def, ← Finset.sum_filter_add_sum_filter_not _ (fun s : Fin S ↦ 2 ≤ n s)]
    suffices h0 : (∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ ¬2 ≤ n s),
        ∑ i : Fin (n s), centeredStratumScore q s i * centeredStratumScore ρ s (π s i)) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hs1 : n s = 1 := by
      have hnot := (Finset.mem_filter.mp hs).2; have h1 := hn s; omega
    simp [centeredStratumScore_eq_zero_of_eq_one q hs1 i]
  rw [hsplit]
  exact (sum_activeStrata_real n fun s ↦
    ∑ i : Fin (n s), centeredStratumScore q s i * centeredStratumScore ρ s (π s i)).symm

private lemma imbensRosenbaumVar_eq_active {S : ℕ} {n : Fin S → ℕ}
    (q ρ : (s : Fin S) → Fin (n s) → ℝ) :
    imbensRosenbaumVar q ρ =
      stratifiedArrayVar (fun t i j ↦
        centeredStratumScore (activeScores q) t i * centeredStratumScore (activeScores ρ) t j) := by
  rw [imbensRosenbaumVar_def, stratifiedArrayVar_def, ← activeStrataIdx_def]
  symm
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
    (sum_activeStrata_real n fun s ↦
      ((n s : ℝ) - 1)⁻¹ * (∑ i : Fin (n s), (centeredStratumScore q s i) ^ 2) *
        (∑ j : Fin (n s), (centeredStratumScore ρ s j) ^ 2))
  simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsz : activeSizes n t = n (activeStratumEquiv n t).1 := rfl
  have hscore_eq : ∀ (x : (s : Fin S) → Fin (n s) → ℝ) (i : Fin (activeSizes n t)),
      centeredStratumScore (activeScores x) t i =
        centeredStratumScore x (activeStratumEquiv n t).1 i := fun x i ↦ by
    simp only [centeredStratumScore, stratumScoreMean, activeScores]
    congr 2
  have hsum_eq : ∀ (x : (s : Fin S) → Fin (n s) → ℝ),
      (∑ i : Fin (activeSizes n t), (centeredStratumScore (activeScores x) t i) ^ 2) =
        ∑ i : Fin (n (activeStratumEquiv n t).1),
          (centeredStratumScore x (activeStratumEquiv n t).1 i) ^ 2 := fun x ↦
    Finset.sum_bij (fun i _ ↦ i) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ h) (fun i _ ↦ ⟨i, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by rw [hscore_eq])
  rw [hsum_eq q, hsum_eq ρ, ← mul_assoc, hsz]

private lemma active_sample_size_bounds {S : ℕ} (n : Fin S → ℕ) (hn : ∀ s, 1 ≤ n s) :
    ((∑ s : Fin S, n s) - S ≤ ∑ t : Fin (activeStrataIdx n).card, activeSizes n t) ∧
      (∑ t : Fin (activeStrataIdx n).card, activeSizes n t ≤ ∑ s : Fin S, n s) := by
  have heff : (∑ s : Fin S, n s) - S = ∑ s : Fin S, (n s - 1) := by
    have h1 : (∑ s : Fin S, (n s - 1)) + S = ∑ s : Fin S, n s :=
      calc (∑ s : Fin S, (n s - 1)) + S = ∑ s : Fin S, ((n s - 1) + 1) := by
            simp [Finset.sum_add_distrib]
        _ = ∑ s : Fin S, n s := Finset.sum_congr rfl fun s _ ↦ by have := hn s; omega
    omega
  dsimp only [activeSizes]; rw [heff, sum_activeStrata_nat n n]
  refine ⟨?_, Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _⟩
  rw [activeStrataIdx_def, ← Finset.sum_filter_add_sum_filter_not _ (fun s : Fin S ↦ 2 ≤ n s)]
  have h0 : (∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ ¬2 ≤ n s), (n s - 1)) = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      have hnot := (Finset.mem_filter.mp hs).2; have h1 := hn s; omega
  rw [h0, add_zero]; exact Finset.sum_le_sum fun s _ ↦ by omega

theorem tendsto_totalSampleSize_of_sub_tendsto {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    (heff : Tendsto (fun r ↦ (∑ s : Fin (S r), n r s) - S r) atTop atTop) :
    Tendsto (fun r ↦ ∑ s : Fin (S r), (n r s : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop] at heff ⊢
  intro b; obtain ⟨m, hm⟩ := exists_nat_ge b; obtain ⟨R, hR⟩ := heff m
  exact ⟨R, fun r hr ↦ hm.trans (by exact_mod_cast (hR r hr).trans (Nat.sub_le _ _))⟩

private lemma sum_centered_rpow_abs_le {m : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ)
    {p : ℝ} (hp : 1 ≤ p) :
    (∑ i : Fin m, |x i - (m : ℝ)⁻¹ * ∑ j : Fin m, x j| ^ p) ≤
      (2 : ℝ) ^ (p + 1) * ∑ i : Fin m, |x i| ^ p := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean_rpow : |(m : ℝ)⁻¹ * ∑ j : Fin m, x j| ^ p ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, |x j| ^ p := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos),
      Real.mul_rpow (inv_nonneg.mpr hm_pos.le) (abs_nonneg _)]
    have hjensen := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
      (f := fun j : Fin m ↦ |x j|) hp (fun _ _ ↦ abs_nonneg _)
    simp only [Finset.card_univ, Fintype.card_fin] at hjensen
    have htri := Real.rpow_le_rpow (abs_nonneg _)
      (Finset.abs_sum_le_sum_abs x Finset.univ) (zero_le_one.trans hp)
    calc (m : ℝ)⁻¹ ^ p * |∑ j : Fin m, x j| ^ p
        ≤ (m : ℝ)⁻¹ ^ p * ((m : ℝ) ^ (p - 1) * ∑ j : Fin m, |x j| ^ p) :=
          mul_le_mul_of_nonneg_left (htri.trans hjensen) (by positivity)
      _ = ((m : ℝ) ^ (-p) * (m : ℝ) ^ (p - 1)) * ∑ j : Fin m, |x j| ^ p := by
          rw [Real.inv_rpow hm_pos.le, Real.rpow_neg hm_pos.le]; ring
      _ = (m : ℝ)⁻¹ * ∑ j : Fin m, |x j| ^ p := by
          rw [← Real.rpow_add hm_pos, show -p + (p - 1) = -1 by ring, Real.rpow_neg_one]
  have hpt : ∀ i : Fin m, |x i - (m : ℝ)⁻¹ * ∑ j : Fin m, x j| ^ p ≤
      (2 : ℝ) ^ p * (|x i| ^ p + |(m : ℝ)⁻¹ * ∑ j : Fin m, x j| ^ p) := by
    intro i; let a := |x i|; let b := |(m : ℝ)⁻¹ * ∑ j : Fin m, x j|
    have hsub : |x i - (m : ℝ)⁻¹ * ∑ j : Fin m, x j| ≤ 2 * max a b :=
      (abs_sub _ _).trans (by linarith [le_max_left a b, le_max_right a b])
    calc |x i - (m : ℝ)⁻¹ * ∑ j : Fin m, x j| ^ p
        ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (abs_nonneg _) hsub (zero_le_one.trans hp)
      _ = (2 : ℝ) ^ p * (max a b) ^ p :=
          Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left (by
          rcases le_total a b with hab | hba
          · rw [max_eq_right hab]; linarith [Real.rpow_nonneg (abs_nonneg (x i)) p]
          · rw [max_eq_left hba]
            linarith [Real.rpow_nonneg (abs_nonneg ((m : ℝ)⁻¹ * ∑ j, x j)) p]) (by positivity)
  calc (∑ i : Fin m, |x i - (m : ℝ)⁻¹ * ∑ j : Fin m, x j| ^ p)
      ≤ ∑ i : Fin m, (2 : ℝ) ^ p * (|x i| ^ p + |(m : ℝ)⁻¹ * ∑ j : Fin m, x j| ^ p) :=
        Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (2 : ℝ) ^ p * ((∑ i : Fin m, |x i| ^ p) +
          (m : ℝ) * |(m : ℝ)⁻¹ * ∑ j : Fin m, x j| ^ p) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ p * ((∑ i : Fin m, |x i| ^ p) +
          (m : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m, |x j| ^ p)) := by gcongr
    _ = (2 : ℝ) ^ (p + 1) * ∑ i : Fin m, |x i| ^ p := by
        rw [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul, ← two_mul, mul_left_comm, ← mul_assoc,
          ← Real.rpow_one_add' zero_le_two (by linarith : (1 : ℝ) + p ≠ 0), add_comm]

private lemma imbensRosenbaumCLT_of_active_lindeberg
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {q ρ : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → ℝ}
    (hn1 : ∀ r s, 1 ≤ n r s)
    (heff : Tendsto (fun r ↦ (∑ s : Fin (S r), n r s) - S r) atTop atTop)
    {lam : ℝ} (hlam : 0 < lam)
    (hvar_ev : ∀ᶠ r in atTop,
      lam ≤ ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ * imbensRosenbaumVar (q r) (ρ r))
    (hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun r ↦
      stratifiedLindebergSum (fun t i j ↦
        centeredStratumScore (activeScores (q r)) t i *
          centeredStratumScore (activeScores (ρ r)) t j) ε) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun r π ↦ (imbensRosenbaumStat (q r) (ρ r) π - imbensRosenbaumMean (q r) (ρ r)) /
        Real.sqrt (imbensRosenbaumVar (q r) (ρ r)))
      atTop (id : ℝ → ℝ) (fun r ↦ uniformStratifiedPermMeasure (n r))
      (ProbabilityTheory.gaussianReal 0 1) := by
  let a_act : (r : ℕ) → (t : Fin (activeStrataIdx (n r)).card) →
      Fin (activeSizes (n r) t) → Fin (activeSizes (n r) t) → ℝ := fun r t i j ↦
    centeredStratumScore (activeScores (q r)) t i * centeredStratumScore (activeScores (ρ r)) t j
  have hS_act : ∀ᶠ r in atTop, 1 ≤ (activeStrataIdx (n r)).card := by
    filter_upwards [heff.eventually (eventually_gt_atTop 0)] with r hr
    by_contra h0
    have hbd := (active_sample_size_bounds (n r) (hn1 r)).1
    simp [show (activeStrataIdx (n r)).card = 0 by omega] at hbd; omega
  have hcent_act : ∀ᶠ r in atTop, IsCenteredStratifiedArray (a_act r) :=
    Eventually.of_forall fun r ↦
      ⟨fun t j ↦ by
        dsimp only [a_act]; rw [← Finset.sum_mul, sum_centeredStratumScore _
          (le_trans (by decide) (two_le_activeSizes (n r) t)), zero_mul],
       fun t i ↦ by
        dsimp only [a_act]; rw [← Finset.mul_sum, sum_centeredStratumScore _
          (le_trans (by decide) (two_le_activeSizes (n r) t)), mul_zero]⟩
  have hσ_act : ∀ᶠ r in atTop, 0 < stratifiedArrayVar (a_act r) := by
    filter_upwards [hvar_ev, (tendsto_totalSampleSize_of_sub_tendsto heff).eventually
      (eventually_gt_atTop 0)] with r hr hN
    rw [← imbensRosenbaumVar_eq_active]; rw [le_inv_mul_iff₀ hN] at hr; linarith [mul_pos hN hlam]
  have hclt_act := tendstoInDistribution_stratifiedPermStat_of_lindeberg
    hS_act (Eventually.of_forall fun r ↦ two_le_activeSizes (n r)) hcent_act hσ_act hlind
  refine ⟨fun _ ↦ Measurable.aemeasurable .of_discrete, aemeasurable_id, ?_⟩
  have hmap_eq : ∀ r, (uniformStratifiedPermMeasure (n r)).map
      (fun π ↦ (imbensRosenbaumStat (q r) (ρ r) π - imbensRosenbaumMean (q r) (ρ r)) /
        Real.sqrt (imbensRosenbaumVar (q r) (ρ r))) =
      (uniformStratifiedPermMeasure (activeSizes (n r))).map (stratifiedPermStat (a_act r)) := by
    intro r
    have hfun : (fun π : StratifiedPerm (n r) ↦
        (imbensRosenbaumStat (q r) (ρ r) π - imbensRosenbaumMean (q r) (ρ r)) /
          Real.sqrt (imbensRosenbaumVar (q r) (ρ r))) =
        (stratifiedPermStat (a_act r)) ∘ (restrictToActivePerm (n r)) := by
      ext π; rw [Function.comp_apply, stratifiedPermStat_def, ← imbensRosenbaumVar_eq_active,
        imbensRosenbaumStat_sub_mean_active (hn1 r),
        imbensRosenbaumStat_sub_mean fun t ↦ le_trans (by decide) (two_le_activeSizes (n r) t)]
    rw [hfun, ← Measure.map_map .of_discrete .of_discrete, map_restrictToActivePerm_uniform]
  simpa only [Measure.map_id, hmap_eq] using hclt_act.tendsto

private lemma jensen_rpow_half_sum {m : ℕ} (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (p : ℝ) :
    (∑ i : Fin m, (f i) ^ p) ≤ ((m : ℝ) * ∑ i : Fin m, (f i) ^ (2 * p)) ^ (1 / 2 : ℝ) := by
  have h1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
    (f := fun i : Fin m ↦ (f i) ^ p) (by norm_num : (1 : ℝ) ≤ 2)
    (fun i _ ↦ Real.rpow_nonneg (hf i) p)
  simp only [Finset.card_univ, Fintype.card_fin, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one] at h1
  have h2 : (∑ i : Fin m, ((f i) ^ p) ^ (2 : ℝ)) = ∑ i : Fin m, (f i) ^ (2 * p) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Real.rpow_mul (hf i), show p * 2 = 2 * p by ring]
  rw [h2] at h1
  calc _ = ((∑ i : Fin m, (f i) ^ p) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hf i) p),
          show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
    _ ≤ ((m : ℝ) * ∑ i : Fin m, (f i) ^ (2 * p)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hf i) p) _)
          h1 (by norm_num)

private lemma active_centered_rpow_sum_le {S : ℕ} {n : Fin S → ℕ}
    (x : (s : Fin S) → Fin (n s) → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ t : Fin (activeStrataIdx n).card,
      ∑ i : Fin (activeSizes n t), |centeredStratumScore (activeScores x) t i| ^ p) ≤
      (2 : ℝ) ^ (p + 1) * ∑ s : Fin S, ∑ i : Fin (n s), |x s i| ^ p := by
  calc (∑ t : Fin (activeStrataIdx n).card,
        ∑ i : Fin (activeSizes n t), |centeredStratumScore (activeScores x) t i| ^ p)
      ≤ ∑ t : Fin (activeStrataIdx n).card,
          (2 : ℝ) ^ (p + 1) * ∑ i : Fin (activeSizes n t), |activeScores x t i| ^ p :=
        Finset.sum_le_sum fun t _ ↦ sum_centered_rpow_abs_le
          (le_trans (by decide) (two_le_activeSizes n t)) _ hp
    _ = (2 : ℝ) ^ (p + 1) * ∑ s ∈ activeStrataIdx n, ∑ i : Fin (n s), |x s i| ^ p := by
        rw [← Finset.mul_sum]; congr 1; dsimp only [activeScores, activeSizes]
        exact sum_activeStrata_real n fun s ↦ ∑ i : Fin (n s), |x s i| ^ p
    _ ≤ (2 : ℝ) ^ (p + 1) * ∑ s : Fin S, ∑ i : Fin (n s), |x s i| ^ p :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (activeStrataIdx n))
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
          (by positivity)

/-- **Proposition 4.1(a) (`\label{prop: SRIVa}`, Appendix D)**: asymptotic normality of the
standardized Imbens–Rosenbaum IV statistic under `(4 + δ)`-th moment bounds as `(n - S) → ∞`. -/
theorem imbensRosenbaumCLT_of_fourth_moment
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {q ρ : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → ℝ}
    (hn1 : ∀ r s, 1 ≤ n r s)
    (heff : Tendsto (fun r ↦ (∑ s : Fin (S r), n r s) - S r) atTop atTop)
    (hvar : ∃ lam > 0, ∀ᶠ r in atTop,
      lam ≤ ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ * imbensRosenbaumVar (q r) (ρ r))
    {M₀ δ : ℝ} (hM₀ : 0 < M₀) (hδ : 0 < δ)
    (hρ : ∀ r, ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), |ρ r s i| ^ (4 + δ) < M₀)
    (hq : ∀ r, ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), |q r s i| ^ (4 + δ) < M₀) :
    TendstoInDistribution
      (fun r π ↦ (imbensRosenbaumStat (q r) (ρ r) π - imbensRosenbaumMean (q r) (ρ r)) /
        Real.sqrt (imbensRosenbaumVar (q r) (ρ r)))
      atTop (id : ℝ → ℝ) (fun r ↦ uniformStratifiedPermMeasure (n r))
      (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨lam, hlam, hvar_ev⟩ := hvar
  have hN_atTop := tendsto_totalSampleSize_of_sub_tendsto heff
  refine imbensRosenbaumCLT_of_active_lindeberg hn1 heff hlam hvar_ev fun ε hε ↦ ?_
  let C_const : ℝ := ε⁻¹ ^ (δ / 2) * lam ^ (-(1 + δ / 4)) * (2 : ℝ) ^ (5 + δ) * M₀
  have hdom : Tendsto (fun r ↦ C_const * (∑ s : Fin (S r), (n r s : ℝ)) ^ (-δ / 4))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun r ↦ (∑ s : Fin (S r), (n r s : ℝ)) ^ (-δ / 4)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by positivity : 0 < δ / 4)).comp hN_atTop).congr fun r ↦
        congrArg (fun e : ℝ ↦ (∑ s : Fin (S r), (n r s : ℝ)) ^ e) (by ring)
    simpa using hpow.const_mul C_const
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun r ↦ stratifiedLindebergSum_nonneg
      (fun t ↦ le_trans (by decide) (two_le_activeSizes (n r) t)) _ ε) ?_
  filter_upwards [hvar_ev, hN_atTop.eventually (eventually_gt_atTop 0)] with r hr hN_pos
  set N : ℝ := ∑ s : Fin (S r), (n r s : ℝ)
  set m_act := activeSizes (n r)
  set q_tilde := centeredStratumScore (activeScores (q r))
  set rho_tilde := centeredStratumScore (activeScores (ρ r))
  set a_act := fun t i j ↦ q_tilde t i * rho_tilde t j
  have hσ_ge : lam * N ≤ stratifiedArrayVar a_act := by
    rw [← imbensRosenbaumVar_eq_active, mul_comm]; exact (le_inv_mul_iff₀ hN_pos).mp hr
  have hvar_rpow : (stratifiedArrayVar a_act) ^ (-(2 + δ / 2) / 2) ≤
      lam ^ (-(1 + δ / 4)) * N ^ (-(1 + δ / 4)) := by
    rw [show -(2 + δ / 2) / 2 = -(1 + δ / 4) by ring]
    exact (Real.rpow_le_rpow_of_nonpos (mul_pos hlam hN_pos) hσ_ge (by linarith)).trans_eq
      (Real.mul_rpow hlam.le hN_pos.le)
  have hscore_bd : ∀ (x : (s : Fin (S r)) → Fin (n r s) → ℝ),
      N⁻¹ * ∑ s : Fin (S r), ∑ i : Fin (n r s), |x s i| ^ (4 + δ) < M₀ →
      (∑ t : Fin (activeStrataIdx (n r)).card,
        ∑ i : Fin (m_act t), |centeredStratumScore (activeScores x) t i| ^ (4 + δ)) ≤
        (2 : ℝ) ^ (5 + δ) * (N * M₀) := fun x hx ↦ by
    have hsum_all : (∑ s : Fin (S r), ∑ i : Fin (n r s), |x s i| ^ (4 + δ)) ≤ N * M₀ := by
      rw [inv_mul_lt_iff₀ hN_pos] at hx; linarith
    simpa only [show 4 + δ + 1 = 5 + δ by ring] using
      (active_centered_rpow_sum_le x (by linarith : (1 : ℝ) ≤ 4 + δ)).trans
        (mul_le_mul_of_nonneg_left hsum_all (by positivity))
  have hprod_sum : ∀ t : Fin (activeStrataIdx (n r)).card,
      (m_act t : ℝ)⁻¹ * ∑ i : Fin (m_act t), ∑ j : Fin (m_act t), |a_act t i j| ^ (2 + δ / 2) ≤
      (∑ i : Fin (m_act t), |q_tilde t i| ^ (4 + δ)) ^ (1 / 2 : ℝ) *
      (∑ j : Fin (m_act t), |rho_tilde t j| ^ (4 + δ)) ^ (1 / 2 : ℝ) := fun t ↦ by
    have ht_pos : (0 : ℝ) < (m_act t : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (two_le_activeSizes (n r) t))
    dsimp only [a_act]
    simp_rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      ← Finset.mul_sum, ← Finset.sum_mul]
    have hjens_q := jensen_rpow_half_sum (fun i : Fin (m_act t) ↦ |q_tilde t i|)
      (fun _ ↦ abs_nonneg _) (2 + δ / 2)
    have hjens_ρ := jensen_rpow_half_sum (fun j : Fin (m_act t) ↦ |rho_tilde t j|)
      (fun _ ↦ abs_nonneg _) (2 + δ / 2)
    rw [show 2 * (2 + δ / 2) = 4 + δ by ring] at hjens_q hjens_ρ
    calc _ ≤ (m_act t : ℝ)⁻¹ *
              (((m_act t : ℝ) * ∑ i, |q_tilde t i| ^ (4 + δ)) ^ (1 / 2 : ℝ) *
                ((m_act t : ℝ) * ∑ j, |rho_tilde t j| ^ (4 + δ)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hjens_q hjens_ρ (by positivity) (by positivity))
              (inv_nonneg.mpr ht_pos.le)
      _ = ((m_act t : ℝ)⁻¹ * ((m_act t : ℝ) ^ (1 / 2 : ℝ) * (m_act t : ℝ) ^ (1 / 2 : ℝ))) *
            ((∑ i, |q_tilde t i| ^ (4 + δ)) ^ (1 / 2 : ℝ) *
              (∑ j, |rho_tilde t j| ^ (4 + δ)) ^ (1 / 2 : ℝ)) := by
          rw [Real.mul_rpow ht_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity),
            Real.mul_rpow ht_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity)]; ring
      _ = _ := by
          rw [← Real.rpow_add ht_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one,
            inv_mul_cancel₀ ht_pos.ne', one_mul]
  have hcs : (∑ t : Fin (activeStrataIdx (n r)).card, (m_act t : ℝ)⁻¹ *
      ∑ i : Fin (m_act t), ∑ j : Fin (m_act t), |a_act t i j| ^ (2 + δ / 2)) ≤
      (2 : ℝ) ^ (5 + δ) * (N * M₀) := by
    have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin (activeStrataIdx (n r)).card))
      (fun t ↦ (∑ i : Fin (m_act t), |q_tilde t i| ^ (4 + δ)) ^ (1 / 2 : ℝ))
      (fun t ↦ (∑ j : Fin (m_act t), |rho_tilde t j| ^ (4 + δ)) ^ (1 / 2 : ℝ))
    have hsq_half : ∀ (y : (t : Fin (activeStrataIdx (n r)).card) → Fin (m_act t) → ℝ),
        (∑ t, ((∑ i, |y t i| ^ (4 + δ)) ^ (1 / 2 : ℝ)) ^ 2) = ∑ t, ∑ i, |y t i| ^ (4 + δ) :=
      fun y ↦ Finset.sum_congr rfl fun t _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    rw [hsq_half, hsq_half] at hcs2
    calc _ ≤ ∑ t : Fin (activeStrataIdx (n r)).card,
              (∑ i : Fin (m_act t), |q_tilde t i| ^ (4 + δ)) ^ (1 / 2 : ℝ) *
              (∑ j : Fin (m_act t), |rho_tilde t j| ^ (4 + δ)) ^ (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ hprod_sum t
      _ = ((∑ t, (∑ i, |q_tilde t i| ^ (4 + δ)) ^ (1 / 2 : ℝ) *
                (∑ j, |rho_tilde t j| ^ (4 + δ)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
              show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ (∑ t, ∑ i, |q_tilde t i| ^ (4 + δ)) ^ (1 / 2 : ℝ) *
            (∑ t, ∑ j, |rho_tilde t j| ^ (4 + δ)) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_two, ← Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (Finset.sum_nonneg fun _ _ ↦ by positivity)]
            exact Real.rpow_le_rpow (sq_nonneg _) hcs2 (by norm_num)
      _ ≤ ((2 : ℝ) ^ (5 + δ) * (N * M₀)) ^ (1 / 2 : ℝ) *
            ((2 : ℝ) ^ (5 + δ) * (N * M₀)) ^ (1 / 2 : ℝ) :=
            mul_le_mul (Real.rpow_le_rpow (by positivity) (hscore_bd (q r) (hq r)) (by norm_num))
              (Real.rpow_le_rpow (by positivity) (hscore_bd (ρ r) (hρ r)) (by norm_num))
              (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (5 + δ) * (N * M₀) := by
            rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
              Real.rpow_one]
  calc stratifiedLindebergSum a_act ε
      ≤ ε⁻¹ ^ (δ / 2) * (stratifiedArrayVar a_act) ^ (-(2 + δ / 2) / 2) *
          ∑ t : Fin (activeStrataIdx (n r)).card, (m_act t : ℝ)⁻¹ *
            ∑ i : Fin (m_act t), ∑ j : Fin (m_act t), |a_act t i j| ^ (2 + δ / 2) :=
        stratifiedLindebergSum_le_lyapunov (lt_of_lt_of_le (mul_pos hlam hN_pos) hσ_ge)
          (half_pos hδ) hε
    _ ≤ ε⁻¹ ^ (δ / 2) * (lam ^ (-(1 + δ / 4)) * N ^ (-(1 + δ / 4))) *
          ((2 : ℝ) ^ (5 + δ) * (N * M₀)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvar_rpow (by positivity)) hcs
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity))
          (by positivity)
    _ = C_const * (N ^ (-(1 + δ / 4)) * N ^ (1 : ℝ)) := by
        dsimp only [C_const]; rw [Real.rpow_one]; ring
    _ = C_const * N ^ (-δ / 4) := by
        rw [← Real.rpow_add hN_pos, show -(1 + δ / 4) + 1 = -δ / 4 by ring]

/-- **Proposition 4.1(b) (`\label{prop: SRIVa}`, Appendix D)**: asymptotic normality of the
standardized Imbens–Rosenbaum IV statistic when `n^{-1/2} max_{s,i} |ρ_{si}| → 0`,
`n^{-1} ∑_{s,i} |ρ_{si}|^2 < M₀`, and `max_s n_s^{-1} ∑_i |q_{si}|^{2+δ} < M₀` as `(n - S) → ∞`. -/
theorem imbensRosenbaumCLT_of_max_bound
    {S : ℕ → ℕ} {n : (r : ℕ) → Fin (S r) → ℕ}
    {q ρ : (r : ℕ) → (s : Fin (S r)) → Fin (n r s) → ℝ}
    (hn1 : ∀ r s, 1 ≤ n r s)
    (heff : Tendsto (fun r ↦ (∑ s : Fin (S r), n r s) - S r) atTop atTop)
    (hvar : ∃ lam > 0, ∀ᶠ r in atTop,
      lam ≤ ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ * imbensRosenbaumVar (q r) (ρ r))
    {M₀ δ : ℝ} (hM₀ : 0 < M₀) (hδ : 0 < δ)
    (hρ_max : ∀ η : ℝ, 0 < η → ∀ᶠ r in atTop, ∀ s i,
      (Real.sqrt (∑ s' : Fin (S r), (n r s' : ℝ)))⁻¹ * |ρ r s i| < η)
    (hρ_sq : ∀ᶠ r in atTop, ((∑ s : Fin (S r), (n r s : ℝ)))⁻¹ *
      ∑ s : Fin (S r), ∑ i : Fin (n r s), |ρ r s i| ^ 2 < M₀)
    (hq_mom : ∀ r s, (n r s : ℝ)⁻¹ * ∑ i : Fin (n r s), |q r s i| ^ (2 + δ) < M₀) :
    TendstoInDistribution
      (fun r π ↦ (imbensRosenbaumStat (q r) (ρ r) π - imbensRosenbaumMean (q r) (ρ r)) /
        Real.sqrt (imbensRosenbaumVar (q r) (ρ r)))
      atTop (id : ℝ → ℝ) (fun r ↦ uniformStratifiedPermMeasure (n r))
      (ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨lam, hlam, hvar_ev⟩ := hvar
  have hN_atTop := tendsto_totalSampleSize_of_sub_tendsto heff
  refine imbensRosenbaumCLT_of_active_lindeberg hn1 heff hlam hvar_ev fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]; intro γ hγ
  let K_const : ℝ := lam⁻¹ * (ε * Real.sqrt lam)⁻¹ ^ δ * (8 * M₀) * ((2 : ℝ) ^ (3 + δ) * M₀)
  let η : ℝ := (γ / (2 * K_const)) ^ δ⁻¹
  have hη : 0 < η := Real.rpow_pos_of_pos (by positivity) _
  filter_upwards [hvar_ev, hN_atTop.eventually (eventually_gt_atTop 0),
    hρ_max (η / 2) (half_pos hη), hρ_sq] with r hr hN_pos hmax_r hρ_sq_r
  set N : ℝ := ∑ s : Fin (S r), (n r s : ℝ)
  set m_act := activeSizes (n r)
  set q_tilde := centeredStratumScore (activeScores (q r))
  set rho_tilde := centeredStratumScore (activeScores (ρ r))
  set a_act := fun t i j ↦ q_tilde t i * rho_tilde t j
  have hσ_ge : lam * N ≤ stratifiedArrayVar (n := m_act) a_act := by
    rw [← imbensRosenbaumVar_eq_active, mul_comm]; exact (le_inv_mul_iff₀ hN_pos).mp hr
  have hsqrt_σ : Real.sqrt lam * Real.sqrt N ≤
      Real.sqrt (stratifiedArrayVar (n := m_act) a_act) := by
    rw [← Real.sqrt_mul hlam.le]; exact Real.sqrt_le_sqrt hσ_ge
  have hρ_tilde_max : ∀ t j, (Real.sqrt N)⁻¹ * |rho_tilde t j| < η := by
    intro t j; let s := (activeStratumEquiv (n r) t).1
    have hs_pos : (0 : ℝ) < (n r s : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (two_le_activeSizes (n r) t))
    have hmean_le : |stratumScoreMean (ρ r) s| ≤ (η / 2) * Real.sqrt N := by
      rw [stratumScoreMean_def, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      have hsum_le : |∑ i : Fin (n r s), ρ r s i| ≤ (n r s : ℝ) * ((η / 2) * Real.sqrt N) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin (n r s), |ρ r s i|
            ≤ ∑ _i : Fin (n r s), (η / 2) * Real.sqrt N := Finset.sum_le_sum fun i _ ↦ by
              have hi := hmax_r s i; rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)] at hi; linarith
          _ = (n r s : ℝ) * ((η / 2) * Real.sqrt N) := by simp [nsmul_eq_mul]
      calc (n r s : ℝ)⁻¹ * |∑ i : Fin (n r s), ρ r s i|
          ≤ (n r s : ℝ)⁻¹ * ((n r s : ℝ) * ((η / 2) * Real.sqrt N)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hs_pos.le)
        _ = (η / 2) * Real.sqrt N := by field_simp
    have hj := hmax_r s j; rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)] at hj
    have habs : |rho_tilde t j| ≤ |ρ r s j| + |stratumScoreMean (ρ r) s| :=
      abs_sub (ρ r s j) (stratumScoreMean (ρ r) s)
    rw [inv_mul_lt_iff₀ (Real.sqrt_pos.mpr hN_pos)]
    linarith [show Real.sqrt N * (η / 2) = (η / 2) * Real.sqrt N by ring,
      show Real.sqrt N * η = η * Real.sqrt N by ring]
  have hterm : ∀ t i j,
      (if ε < (Real.sqrt (stratifiedArrayVar (n := m_act) a_act))⁻¹ * |a_act t i j|
       then (a_act t i j) ^ 2 else 0) ≤
        (η / (ε * Real.sqrt lam)) ^ δ * |q_tilde t i| ^ (2 + δ) * |rho_tilde t j| ^ 2 := by
    intro t i j; split_ifs with hgt
    · have hq_pos : 0 < |q_tilde t i| := by
        by_contra h0
        have hq0 : |q_tilde t i| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        simp [a_act, hq0] at hgt; linarith
      have h1 : ε < (Real.sqrt lam * Real.sqrt N)⁻¹ * (|q_tilde t i| * |rho_tilde t j|) :=
        hgt.trans_le (by
          dsimp only [a_act]; rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hsqrt_σ) (by positivity))
      have h2 : ε * Real.sqrt lam < ((Real.sqrt N)⁻¹ * |rho_tilde t j|) * |q_tilde t i| := by
        calc ε * Real.sqrt lam
            < ((Real.sqrt lam * Real.sqrt N)⁻¹ * (|q_tilde t i| * |rho_tilde t j|)) *
                Real.sqrt lam :=
              mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hlam)
          _ = ((Real.sqrt N)⁻¹ * |rho_tilde t j|) * |q_tilde t i| := by
              rw [mul_inv]; field_simp [(Real.sqrt_pos.mpr hlam).ne']
      have h3 : 1 ≤ (η / (ε * Real.sqrt lam)) * |q_tilde t i| := by
        have hlt := h2.trans (mul_lt_mul_of_pos_right (hρ_tilde_max t j) hq_pos)
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]; exact hlt.le
      have hrpow1 : (1 : ℝ) ≤ (η / (ε * Real.sqrt lam)) ^ δ * |q_tilde t i| ^ δ := by
        rw [← Real.mul_rpow (by positivity) (abs_nonneg _)]; exact Real.one_le_rpow h3 hδ.le
      have hsq_split : (a_act t i j) ^ 2 = |q_tilde t i| ^ (2 : ℝ) * |rho_tilde t j| ^ 2 := by
        simp only [a_act, mul_pow, sq_abs, Real.rpow_two]
      rw [hsq_split, Real.rpow_add hq_pos 2 δ]
      calc |q_tilde t i| ^ (2 : ℝ) * |rho_tilde t j| ^ 2
          = (|q_tilde t i| ^ (2 : ℝ) * 1) * |rho_tilde t j| ^ 2 := by ring
        _ ≤ (|q_tilde t i| ^ (2 : ℝ) *
              ((η / (ε * Real.sqrt lam)) ^ δ * |q_tilde t i| ^ δ)) * |rho_tilde t j| ^ 2 := by
            gcongr
        _ = _ := by ring
    · positivity
  have hρ_sum_bd : (∑ t : Fin (activeStrataIdx (n r)).card,
      ∑ j : Fin (m_act t), |rho_tilde t j| ^ 2) ≤ 8 * (N * M₀) := by
    have hsum_all : (∑ s : Fin (S r), ∑ j : Fin (n r s), |ρ r s j| ^ 2) ≤ N * M₀ := by
      have := hρ_sq_r; rw [inv_mul_lt_iff₀ hN_pos] at this; linarith
    have hact := active_centered_rpow_sum_le (ρ r) (by norm_num : (1 : ℝ) ≤ 2)
    rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] at hact
    simp_rw [Real.rpow_two] at hact
    exact hact.trans (mul_le_mul_of_nonneg_left hsum_all (by norm_num))
  have hq_stratum_bd : ∀ t : Fin (activeStrataIdx (n r)).card,
      (m_act t : ℝ)⁻¹ * ∑ i : Fin (m_act t), |q_tilde t i| ^ (2 + δ) ≤
        (2 : ℝ) ^ (3 + δ) * M₀ := fun t ↦ by
    let s := (activeStratumEquiv (n r) t).1
    have ht_pos : (0 : ℝ) < (m_act t : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (two_le_activeSizes (n r) t))
    calc (m_act t : ℝ)⁻¹ * ∑ i : Fin (m_act t), |q_tilde t i| ^ (2 + δ)
        ≤ (m_act t : ℝ)⁻¹ *
            ((2 : ℝ) ^ (3 + δ) * ∑ i : Fin (m_act t), |activeScores (q r) t i| ^ (2 + δ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ht_pos.le)
          dsimp only [q_tilde]
          simpa only [centeredStratumScore_def, stratumScoreMean_def,
            show 2 + δ + 1 = 3 + δ by ring] using sum_centered_rpow_abs_le
            (le_trans (by decide) (two_le_activeSizes (n r) t)) _ (by linarith : (1 : ℝ) ≤ 2 + δ)
      _ = (2 : ℝ) ^ (3 + δ) *
            ((n r s : ℝ)⁻¹ * ∑ i : Fin (n r s), |q r s i| ^ (2 + δ)) := by
          change (n r s : ℝ)⁻¹ * ((2 : ℝ) ^ (3 + δ) * ∑ i : Fin (n r s), |q r s i| ^ (2 + δ)) = _
          ring
      _ ≤ (2 : ℝ) ^ (3 + δ) * M₀ := by gcongr; exact (hq_mom r s).le
  have hlind_le : stratifiedLindebergSum (n := m_act) a_act ε ≤ K_const * η ^ δ := by
    rw [stratifiedLindebergSum_def]
    calc (stratifiedArrayVar (n := m_act) a_act)⁻¹ *
          ∑ t : Fin (activeStrataIdx (n r)).card, (m_act t : ℝ)⁻¹ *
            ∑ i : Fin (m_act t), ∑ j : Fin (m_act t),
              (if ε < (Real.sqrt (stratifiedArrayVar (n := m_act) a_act))⁻¹ * |a_act t i j|
               then (a_act t i j) ^ 2 else 0)
        ≤ (lam * N)⁻¹ * ∑ t : Fin (activeStrataIdx (n r)).card, (m_act t : ℝ)⁻¹ *
            ∑ i : Fin (m_act t), ∑ j : Fin (m_act t),
              (η / (ε * Real.sqrt lam)) ^ δ * |q_tilde t i| ^ (2 + δ) * |rho_tilde t j| ^ 2 :=
          mul_le_mul (inv_anti₀ (mul_pos hlam hN_pos) hσ_ge)
            (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm t i j) (by positivity))
            (Finset.sum_nonneg fun s _ ↦ mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
            (by positivity)
      _ = (lam * N)⁻¹ * (η / (ε * Real.sqrt lam)) ^ δ *
            ∑ t : Fin (activeStrataIdx (n r)).card,
              ((m_act t : ℝ)⁻¹ * ∑ i : Fin (m_act t), |q_tilde t i| ^ (2 + δ)) *
              (∑ j : Fin (m_act t), |rho_tilde t j| ^ 2) := by
          rw [Finset.mul_sum (a := (lam * N)⁻¹),
            Finset.mul_sum (a := (lam * N)⁻¹ * (η / (ε * Real.sqrt lam)) ^ δ)]
          refine Finset.sum_congr (M := ℝ) rfl fun t _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      _ ≤ (lam * N)⁻¹ * (η / (ε * Real.sqrt lam)) ^ δ *
            (((2 : ℝ) ^ (3 + δ) * M₀) * (8 * (N * M₀))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (∑ t : Fin (activeStrataIdx (n r)).card,
                ((m_act t : ℝ)⁻¹ * ∑ i : Fin (m_act t), |q_tilde t i| ^ (2 + δ)) *
                (∑ j : Fin (m_act t), |rho_tilde t j| ^ 2))
              ≤ ∑ t : Fin (activeStrataIdx (n r)).card,
                  ((2 : ℝ) ^ (3 + δ) * M₀) * (∑ j : Fin (m_act t), |rho_tilde t j| ^ 2) :=
                Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_right (hq_stratum_bd t)
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            _ = ((2 : ℝ) ^ (3 + δ) * M₀) *
                  ∑ t : Fin (activeStrataIdx (n r)).card,
                    ∑ j : Fin (m_act t), |rho_tilde t j| ^ 2 :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ((2 : ℝ) ^ (3 + δ) * M₀) * (8 * (N * M₀)) :=
                mul_le_mul_of_nonneg_left hρ_sum_bd (by positivity)
      _ = K_const * η ^ δ := by
          dsimp only [K_const]
          rw [div_eq_mul_inv, Real.mul_rpow hη.le (by positivity), mul_inv]; field_simp
  have hKη : K_const * η ^ δ = γ / 2 := by
    dsimp only [η]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ.ne', Real.rpow_one]
    have hK_ne : K_const ≠ 0 := by dsimp only [K_const]; positivity
    field_simp [hK_ne]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (stratifiedLindebergSum_nonneg
    (fun t ↦ le_trans (by decide) (two_le_activeSizes (n r) t)) _ ε)]; linarith

end Papers.arxiv_2402_14764
