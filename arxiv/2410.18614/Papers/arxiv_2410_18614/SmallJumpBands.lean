module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.LevyKineticProcess
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2410_18614.Witnesses
import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
import TauCeti.Probability.Distributions.CompoundPoisson.Moments
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Dyadic Small-Jump Shells and Compensated PRM Band Martingales

Dyadic norm shells, small-jump `σ`-finiteness, vector-valued Poisson random measure band sums,
exact compound Poisson marginal laws and moments, and Doob's $L^2$ maximal inequality on
`Measure (ℝ × EuclideanSpace ℝ (Fin d))` for Haojie Hou and Xicheng Zhang, *"Heat kernel estimates
for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* **Dyadic norm shells and small-jump `σ`-finiteness**: `dyadicJumpShell`, `dyadicJumpTruncSet`,
  `integrable_norm_sq_of_isLevyMeasure_closedBall`, `sigmaFinite_of_isLevyMeasure_closedBall`,
  `isLevyMeasure_and_shell_bound_smallJumpMeasure0`.
* **Vector-valued PRM band integrals, laws, moments, and Doob $L^2$ maximal inequality**:
  `smallJumpIntensity`, `smallJumpPrmLaw`, `measurable_prmLintegFun`, `prmVecSum`, `prmVecCompBand`,
  `prmVecCompTrunc`, `isCadlag_prmVecCompBand_of_finite`, `hasLaw_prmVecSum_Ioc`,
  `charFun_map_prmVecSum_Ioc`, `prmVecSum_Ioc_moments`, `prmVecCompBand_moments`,
  `doob_prmCoordCompBand`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.3 & Section 2: finite-band compensated PRM building blocks for $L_t^{(0)}$ and
    $L_t^{(0,1)}$.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti.Probability (IsPoissonRandomMeasure compoundPoissonMeasure finitePoissonLaw)
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

/-! ### Dyadic norm shells and small-jump Lévy measure estimates -/

section DyadicShells

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- The $k$-th dyadic jump-size shell $\{x \in \mathbb{R}^d : 2^{-(k+1)} < \|x\| \le 2^{-k}\}$. -/
@[expose] def dyadicJumpShell (k : ℕ) : Set Ed :=
  {x : Ed | (2 : ℝ)⁻¹ ^ (k + 1) < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ)⁻¹ ^ k}

theorem dyadicJumpShell_def (k : ℕ) :
    dyadicJumpShell (d := d) k =
      {x : Ed | (2 : ℝ)⁻¹ ^ (k + 1) < ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ)⁻¹ ^ k} := rfl

/-- The $n$-step truncated small-jump annulus $\{x \in \mathbb{R}^d : 2^{-n} < \|x\| \le 1\}$. -/
@[expose] def dyadicJumpTruncSet (n : ℕ) : Set Ed :=
  {x : Ed | (2 : ℝ)⁻¹ ^ n < ‖x‖ ∧ ‖x‖ ≤ 1}

theorem dyadicJumpTruncSet_def (n : ℕ) :
    dyadicJumpTruncSet (d := d) n = {x : Ed | (2 : ℝ)⁻¹ ^ n < ‖x‖ ∧ ‖x‖ ≤ 1} := rfl

theorem measurableSet_dyadicJumpShell (k : ℕ) :
    MeasurableSet (dyadicJumpShell (d := d) k) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

theorem measurableSet_dyadicJumpTruncSet (n : ℕ) :
    MeasurableSet (dyadicJumpTruncSet (d := d) n) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

@[simp] theorem dyadicJumpTruncSet_zero :
    dyadicJumpTruncSet (d := d) 0 = ∅ := by
  ext x; simp only [dyadicJumpTruncSet_def, pow_zero, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro ⟨h1, h2⟩; linarith

theorem dyadicJumpShell_subset_closedBall (k : ℕ) :
    dyadicJumpShell (d := d) k ⊆ closedBall (0 : Ed) 1 := by
  intro x hx
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact hx.2.trans (pow_le_one₀ (by positivity) (by norm_num))

theorem dyadicJumpTruncSet_subset_closedBall (n : ℕ) :
    dyadicJumpTruncSet (d := d) n ⊆ closedBall (0 : Ed) 1 := by
  intro x hx
  simpa [Metric.mem_closedBall, dist_zero_right] using hx.2

theorem disjoint_dyadicJumpTruncSet_shell (n : ℕ) :
    Disjoint (dyadicJumpTruncSet (d := d) n) (dyadicJumpShell (d := d) n) :=
  disjoint_left.2 fun _ hx hy ↦ not_lt_of_ge hy.2 hx.1

theorem dyadicJumpTruncSet_succ (n : ℕ) :
    dyadicJumpTruncSet (d := d) (n + 1) = dyadicJumpTruncSet n ∪ dyadicJumpShell n := by
  ext x
  simp only [dyadicJumpTruncSet_def, dyadicJumpShell_def, mem_ofPred_eq, mem_union]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · rcases lt_or_ge ((2 : ℝ)⁻¹ ^ n) ‖x‖ with hlt | hge
    · exact Or.inl ⟨hlt, h2⟩
    · exact Or.inr ⟨h1, hge⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨lt_of_le_of_lt ?_ h1, h2⟩
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    · exact ⟨h1, h2.trans (pow_le_one₀ (by positivity) (by norm_num))⟩

theorem pairwiseDisjoint_dyadicJumpShell :
    Pairwise (Disjoint on dyadicJumpShell (d := d)) := by
  intro j k hjk
  wlog hlt : j < k generalizing j k
  · exact (this hjk.symm (lt_of_le_of_ne (not_lt.1 hlt) hjk.symm)).symm
  refine disjoint_left.2 fun x hxj hxk ↦ ?_
  have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
  linarith [hxj.1, hxk.2]

theorem iUnion_dyadicJumpTruncSet :
    (⋃ n : ℕ, dyadicJumpTruncSet (d := d) n) = {x : Ed | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} := by
  ext x
  simp only [mem_iUnion, dyadicJumpTruncSet_def, mem_ofPred_eq]
  refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨lt_trans (by positivity) h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds h1)).exists
  exact ⟨n, hn, h2⟩

theorem iUnion_dyadicJumpShell :
    (⋃ k : ℕ, dyadicJumpShell (d := d) k) = {x : Ed | 0 < ‖x‖ ∧ ‖x‖ ≤ 1} := by
  rw [← iUnion_dyadicJumpTruncSet]
  apply Subset.antisymm
  · refine iUnion_subset fun k x hx ↦ mem_iUnion.2 ⟨k + 1, ?_⟩
    rw [dyadicJumpTruncSet_succ]; exact Or.inr hx
  · refine iUnion_subset fun n ↦ ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [dyadicJumpTruncSet_succ]
      exact union_subset ih (subset_iUnion _ n)

/-- Any Lévy measure supported in the closed unit ball integrates $\|x\|^2$. -/
theorem integrable_norm_sq_of_isLevyMeasure_closedBall {ν : Measure Ed}
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0) :
    Integrable (fun x : Ed ↦ ‖x‖ ^ 2) ν := by
  refine hν.integrable_min_one_norm_sq.congr ?_
  have hae : ∀ᵐ x ∂ν, x ∈ closedBall (0 : Ed) 1 := by
    rw [ae_iff]; exact hsupp
  filter_upwards [hae] with x hx
  simp only [Metric.mem_closedBall, dist_zero_right] at hx
  exact min_eq_right (by nlinarith [norm_nonneg x])

/-- Any Lévy measure gives finite mass to $\{x : r_0 < \|x\|\}$ for every $r_0 > 0$. -/
theorem measure_norm_gt_lt_top_of_isLevyMeasure {ν : Measure Ed} (hν : IsLevyMeasure ν)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ν {x : Ed | r₀ < ‖x‖} < ∞ := by
  let m : ℝ := min (r₀ ^ 2) 1
  have hm_pos : 0 < m := lt_min (sq_pos_of_pos hr₀) one_pos
  have hS : MeasurableSet {x : Ed | r₀ < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  calc ν {x : Ed | r₀ < ‖x‖}
      = ∫⁻ _ in {x : Ed | r₀ < ‖x‖}, 1 ∂ν := by rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ x in {x : Ed | r₀ < ‖x‖},
          ENNReal.ofReal (m⁻¹ * min (‖x‖ ^ 2) 1) ∂ν := by
        refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hx ↦ ?_)
        have hle : m ≤ min (‖x‖ ^ 2) 1 :=
          min_le_min_right 1 (pow_le_pow_left₀ hr₀.le (le_of_lt hx) 2)
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm_pos.ne').symm
          _ ≤ m⁻¹ * min (‖x‖ ^ 2) 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hm_pos.le)
    _ ≤ ∫⁻ x, ENNReal.ofReal (m⁻¹ * min (‖x‖ ^ 2) 1) ∂ν := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal m⁻¹ * ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂ν := by
        simp_rw [ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le)]
        exact lintegral_const_mul _ (by fun_prop)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2

theorem measure_dyadicJumpShell_lt_top {ν : Measure Ed} (hν : IsLevyMeasure ν) (k : ℕ) :
    ν (dyadicJumpShell k) < ∞ :=
  (measure_mono fun _ (hx : _ ∈ dyadicJumpShell k) ↦ hx.1).trans_lt
    (measure_norm_gt_lt_top_of_isLevyMeasure hν (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (k + 1)))

theorem measure_dyadicJumpTruncSet_lt_top {ν : Measure Ed} (hν : IsLevyMeasure ν) (n : ℕ) :
    ν (dyadicJumpTruncSet n) < ∞ :=
  (measure_mono fun _ (hx : _ ∈ dyadicJumpTruncSet n) ↦ hx.1).trans_lt
    (measure_norm_gt_lt_top_of_isLevyMeasure hν (pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) n))

/-- Every Lévy measure supported in the closed unit ball is `σ`-finite. -/
theorem sigmaFinite_of_isLevyMeasure_closedBall {ν : Measure Ed}
    (hν : IsLevyMeasure ν) (hsupp : ν (closedBall (0 : Ed) 1)ᶜ = 0) :
    SigmaFinite ν := by
  let A : ℕ → Set Ed := fun m ↦ match m with
    | 0 => ({0} : Set Ed) ∪ (closedBall (0 : Ed) 1)ᶜ
    | k + 1 => dyadicJumpShell k
  refine ⟨⟨⟨A, fun _ ↦ trivial, fun m ↦ ?_, ?_⟩⟩⟩
  · cases m with
    | zero =>
      calc ν (A 0) ≤ ν {0} + ν (closedBall (0 : Ed) 1)ᶜ := measure_union_le _ _
        _ = 0 := by simp [hν.1, hsupp]
        _ < ∞ := ENNReal.zero_lt_top
    | succ k => exact measure_dyadicJumpShell_lt_top hν k
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx0 : x = 0
    · exact ⟨0, Or.inl (mem_singleton_iff.2 hx0)⟩
    · by_cases hx1 : x ∈ closedBall (0 : Ed) 1
      · have hmem : x ∈ {y : Ed | 0 < ‖y‖ ∧ ‖y‖ ≤ 1} :=
          ⟨norm_pos_iff.2 hx0, by simpa [Metric.mem_closedBall, dist_zero_right] using hx1⟩
        rw [← iUnion_dyadicJumpShell] at hmem
        obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
        exact ⟨k + 1, hk⟩
      · exact ⟨0, Or.inr hx1⟩

/-- Bounded-kernel Lévy property and dyadic shell second-moment decay for `smallJumpMeasure0 α g`
under $g(x) \le M$ with $0 \le M$ and $\alpha \in (0, 2)$. -/
theorem isLevyMeasure_and_shell_bound_smallJumpMeasure0 (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {g : Ed → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hM0 : 0 ≤ M) (hg_le : ∀ x, g x ≤ M) :
    IsLevyMeasure (smallJumpMeasure0 α g) ∧
      smallJumpMeasure0 α g (closedBall (0 : Ed) 1)ᶜ = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
        ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α g) ≤
          (M * C) * ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) := by
  have : NeZero d := ⟨by omega⟩
  let κ_one : Ed → ℝ := fun _ ↦ 1
  have hκ1 : IsStableLikeKernel κ_one := isStableLikeKernel_const_one hd
  have hle_meas : smallJumpMeasure0 α g ≤ ENNReal.ofReal M • smallJumpMeasure0 α κ_one := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have hdens_g : Measurable fun w : Ed ↦
        ENNReal.ofReal (if w = 0 then 0 else g w * ‖w‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (hg_meas.mul (continuous_norm.measurable.pow_const _)))
    have hdens_1 : Measurable fun w : Ed ↦
        ENNReal.ofReal (if w = 0 then 0 else κ_one w * ‖w‖ ^ (-(d + α : ℝ))) :=
      Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
        (measurable_const.mul (continuous_norm.measurable.pow_const _)))
    rw [smallJumpMeasure0_def, smallJumpMeasure0_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply hs, Measure.restrict_apply hs,
      stableLikeLevyMeasure_def, stableLikeLevyMeasure_def,
      withDensity_apply _ (hs.inter measurableSet_closedBall),
      withDensity_apply _ (hs.inter measurableSet_closedBall),
      ← lintegral_const_mul _ hdens_1]
    refine setLIntegral_mono (hdens_1.const_mul _) fun w _ ↦ ?_
    by_cases hw0 : w = 0
    · simp [hw0]
    · simp only [hw0, ↓reduceIte, κ_one, one_mul, ← ENNReal.ofReal_mul hM0]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hg_le w) (Real.rpow_nonneg (norm_nonneg w) _))
  have hlevy1 : IsLevyMeasure (smallJumpMeasure0 α κ_one) :=
    isLevyMeasure_smallJumpMeasure0 hd hα0 hα2 hκ1
  have hlevy_g : IsLevyMeasure (smallJumpMeasure0 α g) := by
    refine ⟨le_antisymm ((hle_meas {0}).trans ?_) bot_le, ?_⟩
    · simp [hlevy1.1]
    · calc ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(smallJumpMeasure0 α g)
          ≤ ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1)
              ∂(ENNReal.ofReal M • smallJumpMeasure0 α κ_one) :=
            lintegral_mono' hle_meas le_rfl
        _ = ENNReal.ofReal M *
              ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂(smallJumpMeasure0 α κ_one) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlevy1.2
  have hsupp_g : smallJumpMeasure0 α g (closedBall (0 : Ed) 1)ᶜ = 0 := by
    rw [smallJumpMeasure0_def, Measure.restrict_apply measurableSet_closedBall.compl,
      compl_inter_self, measure_empty]
  have hsq1 : Integrable (fun x : Ed ↦ ‖x‖ ^ 2) (smallJumpMeasure0 α κ_one) :=
    integrable_norm_sq_of_isLevyMeasure_closedBall hlevy1 (by
      rw [smallJumpMeasure0_def, Measure.restrict_apply measurableSet_closedBall.compl,
        compl_inter_self, measure_empty])
  let C : ℝ := ∫ x, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ_one)
  have hC_nn : 0 ≤ C := integral_nonneg fun x ↦ sq_nonneg ‖x‖
  refine ⟨hlevy_g, hsupp_g, C, hC_nn, fun k ↦ ?_⟩
  have hS : MeasurableSet (dyadicJumpShell (d := d) k) := measurableSet_dyadicJumpShell k
  have hsq_g : IntegrableOn (fun x : Ed ↦ ‖x‖ ^ 2) (dyadicJumpShell k) (smallJumpMeasure0 α g) :=
    (integrable_norm_sq_of_isLevyMeasure_closedBall hlevy_g hsupp_g).integrableOn
  have hle_k : ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α g) ≤
      M * ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ_one) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg ‖x‖)
          hsq_g.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg ‖x‖)
          hsq1.integrableOn.aestronglyMeasurable]
    have hlin : ∫⁻ x in dyadicJumpShell k, ENNReal.ofReal (‖x‖ ^ 2) ∂(smallJumpMeasure0 α g) ≤
        ENNReal.ofReal M *
          ∫⁻ x in dyadicJumpShell k, ENNReal.ofReal (‖x‖ ^ 2) ∂(smallJumpMeasure0 α κ_one) := by
      calc ∫⁻ x in dyadicJumpShell k, ENNReal.ofReal (‖x‖ ^ 2) ∂(smallJumpMeasure0 α g)
          ≤ ∫⁻ x in dyadicJumpShell k, ENNReal.ofReal (‖x‖ ^ 2)
              ∂(ENNReal.ofReal M • smallJumpMeasure0 α κ_one) :=
            lintegral_mono' (Measure.restrict_mono Subset.rfl hle_meas) le_rfl
        _ = ENNReal.ofReal M *
              ∫⁻ x in dyadicJumpShell k, ENNReal.ofReal (‖x‖ ^ 2) ∂(smallJumpMeasure0 α κ_one) := by
            rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    have hfin1 : ∫⁻ x in dyadicJumpShell k, ENNReal.ofReal (‖x‖ ^ 2)
        ∂(smallJumpMeasure0 α κ_one) ≠ ∞ := by
      refine ne_of_lt ?_
      calc ∫⁻ x in dyadicJumpShell k, ENNReal.ofReal (‖x‖ ^ 2) ∂(smallJumpMeasure0 α κ_one)
          ≤ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(smallJumpMeasure0 α κ_one) :=
            setLIntegral_le_lintegral _ _
        _ < ∞ := by
            simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
              using hsq1.2
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1) hlin
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0] at htr
  -- Scale `dyadicJumpShell k` to `dyadicJumpShell 0 ⊆ closedBall 0 1` by `x = 2^{-k} y`:
  let r : ℝ := (2 : ℝ)⁻¹ ^ k
  have hr : 0 < r := by positivity
  have hdim : Module.finrank ℝ Ed = d := finrank_euclideanSpace_fin
  have hdens_1 : Measurable fun w : Ed ↦
      ENNReal.ofReal (if w = 0 then 0 else κ_one w * ‖w‖ ^ (-(d + α : ℝ))) :=
    Measurable.ennreal_ofReal (Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_const.mul (continuous_norm.measurable.pow_const _)))
  have hshell_scale : ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ_one) ≤
      r ^ (2 - α) * C := by
    have hsub_cb : dyadicJumpShell (d := d) k ⊆ closedBall (0 : Ed) 1 :=
      dyadicJumpShell_subset_closedBall k
    have heq_st : ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ_one) =
        ∫ x in dyadicJumpShell k, ‖x‖ ^ (2 - (d : ℝ) - α) ∂(volume : Measure Ed) := by
      rw [smallJumpMeasure0_def, Measure.restrict_restrict hS, inter_eq_left.2 hsub_cb,
        stableLikeLevyMeasure_def,
        setIntegral_withDensity_eq_setIntegral_toReal_smul hdens_1
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hS]
      refine setIntegral_congr_fun hS fun x hx ↦ ?_
      have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hx.1
      have hx0 : x ≠ 0 := norm_pos_iff.1 hx_pos
      simp only [hx0, ↓reduceIte, κ_one, one_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hx_pos.le _), smul_eq_mul]
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    have hC_vol : C = ∫ y in closedBall (0 : Ed) 1,
        ‖y‖ ^ (2 - (d : ℝ) - α) ∂(volume : Measure Ed) := by
      dsimp [C]
      rw [smallJumpMeasure0_def, stableLikeLevyMeasure_def,
        setIntegral_withDensity_eq_setIntegral_toReal_smul hdens_1
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_closedBall]
      refine setIntegral_congr_ae measurableSet_closedBall ?_
      have hae0 : ∀ᵐ y : Ed ∂volume, y ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae0] with y hy0 _
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      simp only [hy0, ↓reduceIte, κ_one, one_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hy_pos.le _), smul_eq_mul]
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_pos]
      congr 1; push_cast; ring
    have hint_cb : IntegrableOn (fun y : Ed ↦ ‖y‖ ^ (2 - (d : ℝ) - α))
        (closedBall (0 : Ed) 1) volume := by
      refine ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hfin_sq : ∫⁻ y in closedBall (0 : Ed) 1,
          ENNReal.ofReal (‖y‖ ^ 2) ∂(stableLikeLevyMeasure α κ_one) < ∞ := by
        simpa only [HasFiniteIntegral, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
          smallJumpMeasure0_def] using hsq1.2
      rw [stableLikeLevyMeasure_def, restrict_withDensity measurableSet_closedBall,
        lintegral_withDensity_eq_lintegral_mul₀
          hdens_1.aemeasurable.restrict
          (by fun_prop : Measurable fun y : Ed ↦ ENNReal.ofReal (‖y‖ ^ 2)).aemeasurable] at hfin_sq
      refine lt_of_eq_of_lt ?_ hfin_sq
      refine setLIntegral_congr_fun_ae measurableSet_closedBall ?_
      have hae0 : ∀ᵐ y : Ed ∂volume, y ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hae0] with y hy0 _
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)]
      dsimp only [Pi.mul_apply, κ_one]
      rw [ite_eq_right hy0, one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hy_pos.le _)]
      congr 1
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_pos]
      congr 1; push_cast; ring
    let T : Ed ≃L[ℝ] Ed := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
    have hT_apply : ∀ y : Ed, T y = r • y := fun _ ↦ rfl
    have hT_pre : T ⁻¹' dyadicJumpShell k = dyadicJumpShell 0 := by
      ext y
      simp only [mem_preimage, hT_apply, dyadicJumpShell_def, mem_ofPred_eq, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr, pow_zero]
      have hr_succ : (2 : ℝ)⁻¹ ^ (k + 1) = r * (2 : ℝ)⁻¹ := by dsimp [r]; rw [pow_succ]
      have hr_def : (2 : ℝ)⁻¹ ^ k = r := rfl
      rw [hr_succ, hr_def, pow_one]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
    have hmap_vol : (volume : Measure Ed).map T =
        ENNReal.ofReal (r ^ (-(d : ℝ))) • (volume : Measure Ed) := by
      open scoped Pointwise in
      ext u hu
      rw [Measure.map_apply T.continuous.measurable hu, smul_apply, smul_eq_mul]
      have hpre_u : (T : Ed → Ed) ⁻¹' u = r⁻¹ • u := by
        ext y; simp only [mem_preimage, hT_apply, Set.mem_smul_set]
        exact ⟨fun hy ↦ ⟨r • y, hy, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩,
          by rintro ⟨w, hw, rfl⟩; simpa [smul_smul, mul_inv_cancel₀ hr.ne'] using hw⟩
      rw [hpre_u, Measure.addHaar_smul volume r⁻¹ u, hdim,
        abs_of_pos (pow_pos (inv_pos.mpr hr) d), inv_pow, ← Real.rpow_natCast r d,
        ← Real.rpow_neg hr.le]
    have hchg : ∫ x in dyadicJumpShell k, ‖x‖ ^ (2 - (d : ℝ) - α) ∂(volume : Measure Ed) =
        r ^ (2 - α) * ∫ y in dyadicJumpShell 0, ‖y‖ ^ (2 - (d : ℝ) - α) ∂(volume : Measure Ed) := by
      let F : Ed → ℝ := (dyadicJumpShell k).indicator fun x ↦ ‖x‖ ^ (2 - (d : ℝ) - α)
      have hF_meas : Measurable F := (continuous_norm.measurable.pow_const _).indicator hS
      have hF_int_map : Integrable F ((volume : Measure Ed).map T) := by
        rw [hmap_vol]
        exact ((hint_cb.mono_set hsub_cb).integrable_indicator hS).smul_measure
          ENNReal.ofReal_ne_top
      have h1 := integral_map T.continuous.measurable.aemeasurable hF_int_map.aestronglyMeasurable
      rw [hmap_vol, integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
        smul_eq_mul] at h1
      have hlhs : ∫ x, F x ∂(volume : Measure Ed) =
          r ^ (d : ℝ) * ∫ y, F (T y) ∂(volume : Measure Ed) := by
        have hpos_rd : 0 < r ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hr _
        calc ∫ x, F x ∂(volume : Measure Ed)
            = r ^ (d : ℝ) * (r ^ (-(d : ℝ)) * ∫ x, F x ∂(volume : Measure Ed)) := by
              rw [← mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
          _ = r ^ (d : ℝ) * ∫ y, F (T y) ∂(volume : Measure Ed) := by rw [h1]
      rw [← integral_indicator hS, show (dyadicJumpShell k).indicator
          (fun x : Ed ↦ ‖x‖ ^ (2 - (d : ℝ) - α)) = F from rfl, hlhs]
      have hFT : ∀ y : Ed, F (T y) = r ^ (2 - (d : ℝ) - α) *
          (dyadicJumpShell (d := d) 0).indicator (fun z ↦ ‖z‖ ^ (2 - (d : ℝ) - α)) y := by
        intro y
        by_cases hy : y ∈ dyadicJumpShell (d := d) 0
        · have hyk : T y ∈ dyadicJumpShell k := by rwa [← mem_preimage, hT_pre]
          dsimp only [F]
          rw [Set.indicator_of_mem hyk, Set.indicator_of_mem hy, hT_apply, norm_smul,
            Real.norm_eq_abs, abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg y)]
        · have hyk : T y ∉ dyadicJumpShell k := fun h ↦ hy (by rwa [← hT_pre])
          simp [F, hy, hyk]
      simp_rw [hFT, integral_const_mul, integral_indicator (measurableSet_dyadicJumpShell 0),
        ← mul_assoc, ← Real.rpow_add hr]
      congr 2; ring
    rw [heq_st, hchg, hC_vol]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
    exact setIntegral_mono_set hint_cb
      (ae_of_all _ fun y ↦ Real.rpow_nonneg (norm_nonneg y) _)
      (Eventually.of_forall (dyadicJumpShell_subset_closedBall 0))
  calc ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α g)
      ≤ M * ∫ x in dyadicJumpShell k, ‖x‖ ^ 2 ∂(smallJumpMeasure0 α κ_one) := hle_k
    _ ≤ M * (r ^ (2 - α) * C) := mul_le_mul_of_nonneg_left hshell_scale hM0
    _ = (M * C) * ((2 : ℝ)⁻¹ ^ k) ^ (2 - α) := by dsimp [r]; ring

end DyadicShells

/-! ### Vector-valued PRM band sums, laws, moments, and Doob's $L^2$ maximal inequality -/

section PrmBandProcess

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Space-time intensity `(volume.restrict (Ioi 0)).prod ν` on $\mathbb{R} \times \mathbb{R}^d$. -/
@[expose] def smallJumpIntensity (ν : Measure Ed) : Measure (ℝ × Ed) :=
  (volume.restrict (Ioi (0 : ℝ))).prod ν

theorem smallJumpIntensity_def (ν : Measure Ed) :
    smallJumpIntensity ν = (volume.restrict (Ioi (0 : ℝ))).prod ν := rfl

scoped instance instSigmaFiniteSmallJumpIntensity (ν : Measure Ed) [SigmaFinite ν] :
    SigmaFinite (smallJumpIntensity ν) := by
  change SigmaFinite ((volume.restrict (Ioi (0 : ℝ))).prod ν); infer_instance

/-- Canonical Poisson random measure law on `Measure (ℝ × Ed)` with intensity
`smallJumpIntensity ν`. -/
@[expose] def smallJumpPrmLaw (ν : Measure Ed) [SigmaFinite ν] : Measure (Measure (ℝ × Ed)) :=
  (smallJumpIntensity ν).poissonLaw

theorem smallJumpPrmLaw_def (ν : Measure Ed) [SigmaFinite ν] :
    smallJumpPrmLaw ν = (smallJumpIntensity ν).poissonLaw := rfl

scoped instance instIsProbabilityMeasureSmallJumpPrmLaw (ν : Measure Ed) [SigmaFinite ν] :
    IsProbabilityMeasure (smallJumpPrmLaw ν) := by
  change IsProbabilityMeasure (smallJumpIntensity ν).poissonLaw; infer_instance

theorem isPRM_smallJumpPrmLaw (ν : Measure Ed) [SigmaFinite ν] :
    IsPoissonRandomMeasure (smallJumpPrmLaw ν) id (smallJumpIntensity ν) :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ ↦ Measure.laplaceFunctional_poissonLaw (smallJumpIntensity ν)

private lemma single_apply_ed (x : Fin d) (c : ℝ) (i : Fin d) :
    (EuclideanSpace.single x c : Ed) i = if i = x then c else 0 := by
  simp [EuclideanSpace.single]

private lemma sum_apply_ed {ι : Type*} (s : Finset ι) (v : ι → Ed) (i : Fin d) :
    (∑ x ∈ s, v x) i = ∑ x ∈ s, v x i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Coordinate positive-part PRM integral on a measurable space-time set $A$. -/
@[expose] def prmCoordPos (A : Set (ℝ × Ed)) (i : Fin d) (ω : Measure (ℝ × Ed)) : ℝ :=
  (∫⁻ p in A, ENNReal.ofReal (max (p.2 i) 0) ∂ω).toReal

/-- Coordinate negative-part PRM integral on a measurable space-time set $A$. -/
@[expose] def prmCoordNeg (A : Set (ℝ × Ed)) (i : Fin d) (ω : Measure (ℝ × Ed)) : ℝ :=
  (∫⁻ p in A, ENNReal.ofReal (max (-p.2 i) 0) ∂ω).toReal

/-- Signed coordinate PRM jump sum on a space-time set $A$. -/
@[expose] def prmCoordSum (A : Set (ℝ × Ed)) (i : Fin d) (ω : Measure (ℝ × Ed)) : ℝ :=
  prmCoordPos A i ω - prmCoordNeg A i ω

/-- Vector-valued PRM jump sum on a space-time set $A \subseteq \mathbb{R} \times \mathbb{R}^d$. -/
@[expose] def prmVecSum (A : Set (ℝ × Ed)) (ω : Measure (ℝ × Ed)) : Ed :=
  ∑ i : Fin d, prmCoordSum A i ω • EuclideanSpace.single i (1 : ℝ)

/-- Compensated vector PRM jump-sum path on `(0, t] × B` with drift `t • ∫ x in B, x ∂ν`. -/
@[expose] def prmVecCompBand (ν : Measure Ed) (B : Set Ed) (t : ℝ) (ω : Measure (ℝ × Ed)) : Ed :=
  if 0 ≤ t then prmVecSum (Ioc 0 t ×ˢ B) ω - t • ∫ x in B, x ∂ν else 0

/-- $n$-step truncated compensated small-jump path on `dyadicJumpTruncSet n`. -/
@[expose] def prmVecCompTrunc (ν : Measure Ed) (n : ℕ) (t : ℝ) (ω : Measure (ℝ × Ed)) : Ed :=
  prmVecCompBand ν (dyadicJumpTruncSet n) t ω

theorem prmCoordPos_def (A : Set (ℝ × Ed)) (i : Fin d) (ω : Measure (ℝ × Ed)) :
    prmCoordPos A i ω = (∫⁻ p in A, ENNReal.ofReal (max (p.2 i) 0) ∂ω).toReal := rfl

theorem prmCoordNeg_def (A : Set (ℝ × Ed)) (i : Fin d) (ω : Measure (ℝ × Ed)) :
    prmCoordNeg A i ω = (∫⁻ p in A, ENNReal.ofReal (max (-p.2 i) 0) ∂ω).toReal := rfl

theorem prmCoordSum_def (A : Set (ℝ × Ed)) (i : Fin d) (ω : Measure (ℝ × Ed)) :
    prmCoordSum A i ω = prmCoordPos A i ω - prmCoordNeg A i ω := rfl

theorem prmVecCompBand_def (ν : Measure Ed) (B : Set Ed) (t : ℝ) (ω : Measure (ℝ × Ed)) :
    prmVecCompBand ν B t ω =
      if 0 ≤ t then prmVecSum (Ioc 0 t ×ˢ B) ω - t • ∫ x in B, x ∂ν else 0 := rfl

theorem prmVecCompTrunc_def (ν : Measure Ed) (n : ℕ) (t : ℝ) (ω : Measure (ℝ × Ed)) :
    prmVecCompTrunc ν n t ω = prmVecCompBand ν (dyadicJumpTruncSet n) t ω := rfl

@[simp] theorem prmVecSum_apply (A : Set (ℝ × Ed)) (ω : Measure (ℝ × Ed)) (i : Fin d) :
    prmVecSum A ω i = prmCoordSum A i ω := by
  simp [prmVecSum, sum_apply_ed]

@[simp] theorem prmVecCompBand_zero (ν : Measure Ed) (B : Set Ed) (ω : Measure (ℝ × Ed)) :
    prmVecCompBand ν B 0 ω = 0 := by
  ext i
  simp [prmVecCompBand, prmCoordSum, prmCoordPos, prmCoordNeg]

@[simp] theorem prmVecCompTrunc_zero (ν : Measure Ed) (n : ℕ) (ω : Measure (ℝ × Ed)) :
    prmVecCompTrunc ν n 0 ω = 0 :=
  prmVecCompBand_zero ν _ ω

@[simp] theorem prmVecCompTrunc_zero_step (ν : Measure Ed) (t : ℝ) (ω : Measure (ℝ × Ed)) :
    prmVecCompTrunc ν 0 t ω = 0 := by
  by_cases ht : 0 ≤ t
  · ext i
    simp [prmVecCompTrunc, prmVecCompBand, ht, dyadicJumpTruncSet_zero, prmCoordSum,
      prmCoordPos, prmCoordNeg]
  · simp [prmVecCompTrunc, prmVecCompBand, ht]

theorem abs_coord_le_norm (x : Ed) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm (WithLp.ofLp x) i |>.trans ?_
  · simpa [Real.norm_eq_abs] using h1
  · have hsq : ‖WithLp.ofLp x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [Pi.norm_def]
      have hsup : ((Finset.univ.sup fun j : Fin d ↦ ‖x j‖₊ : ℝ≥0) : ℝ) ^ 2 ≤
          ∑ j : Fin d, ‖x j‖ ^ 2 := by
        by_cases hd0 : d = 0
        · subst hd0; simp
        · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
            Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
          obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hne fun j ↦ ‖x j‖₊
          rw [hmax]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) hj₀
      simpa [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        using hsup
    nlinarith [norm_nonneg (WithLp.ofLp x), norm_nonneg x]

theorem measurable_prmLintegFun {g : ℝ × Ed → ℝ≥0∞} (hg : Measurable g)
    {A : Set (ℝ × Ed)} (hA : MeasurableSet A) :
    Measurable fun ω : Measure (ℝ × Ed) ↦ ∫⁻ p in A, g p ∂ω := by
  simpa only [lintegral_indicator hA] using Measure.measurable_lintegral (hg.indicator hA)

theorem measurable_prmCoordPos {A : Set (ℝ × Ed)} (hA : MeasurableSet A) (i : Fin d) :
    Measurable (prmCoordPos A i) :=
  (measurable_prmLintegFun
    (ENNReal.measurable_ofReal.comp
      ((((EuclideanSpace.proj i).continuous.measurable).comp measurable_snd).max measurable_const))
    hA).ennreal_toReal

theorem measurable_prmCoordNeg {A : Set (ℝ × Ed)} (hA : MeasurableSet A) (i : Fin d) :
    Measurable (prmCoordNeg A i) :=
  (measurable_prmLintegFun
    (ENNReal.measurable_ofReal.comp
      (((((EuclideanSpace.proj i).continuous.measurable).comp measurable_snd).neg).max
        measurable_const))
    hA).ennreal_toReal

theorem measurable_prmCoordSum {A : Set (ℝ × Ed)} (hA : MeasurableSet A) (i : Fin d) :
    Measurable (prmCoordSum A i) :=
  (measurable_prmCoordPos hA i).sub (measurable_prmCoordNeg hA i)

theorem measurable_prmVecSum {A : Set (ℝ × Ed)} (hA : MeasurableSet A) :
    Measurable (prmVecSum A) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_prmCoordSum hA i).smul_const (EuclideanSpace.single i (1 : ℝ))

theorem measurable_prmVecCompBand (ν : Measure Ed) {B : Set Ed} (hB : MeasurableSet B) (t : ℝ) :
    Measurable (prmVecCompBand ν B t) := by
  by_cases ht : 0 ≤ t
  · rw [show prmVecCompBand ν B t = fun ω ↦ prmVecSum (Ioc 0 t ×ˢ B) ω - t • ∫ x in B, x ∂ν from
        funext fun ω ↦ by simp [prmVecCompBand, ht]]
    exact (measurable_prmVecSum (measurableSet_Ioc.prod hB)).sub measurable_const
  · rw [show prmVecCompBand ν B t = fun _ ↦ 0 from
        funext fun ω ↦ by simp [prmVecCompBand, ht]]
    exact measurable_const

theorem measurable_prmVecCompTrunc (ν : Measure Ed) (n : ℕ) (t : ℝ) :
    Measurable (prmVecCompTrunc ν n t) :=
  measurable_prmVecCompBand ν (measurableSet_dyadicJumpTruncSet n) t

theorem prmNormLinteg_ne_top_of_le {B : Set Ed} {t u : ℝ} (htu : t ≤ u)
    {ω : Measure (ℝ × Ed)} (h : ∫⁻ p in Ioc (0 : ℝ) u ×ˢ B, ENNReal.ofReal ‖p.2‖ ∂ω < ∞) :
    ∫⁻ p in Ioc (0 : ℝ) t ×ˢ B, ENNReal.ofReal ‖p.2‖ ∂ω ≠ ∞ :=
  ((lintegral_mono_set (Set.prod_mono (Ioc_subset_Ioc_right htu) Subset.rfl)).trans_lt h).ne

theorem prmPartLinteg_ne_top_of_norm {A : Set (ℝ × Ed)} {ω : Measure (ℝ × Ed)}
    (h : ∫⁻ p in A, ENNReal.ofReal ‖p.2‖ ∂ω ≠ ∞) (i : Fin d) :
    (∫⁻ p in A, ENNReal.ofReal (max (p.2 i) 0) ∂ω ≠ ∞) ∧
      (∫⁻ p in A, ENNReal.ofReal (max (-p.2 i) 0) ∂ω ≠ ∞) := by
  refine ⟨ne_top_of_le_ne_top h (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_),
    ne_top_of_le_ne_top h (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_)⟩
  · exact max_le ((le_abs_self _).trans (abs_coord_le_norm p.2 i)) (norm_nonneg _)
  · exact max_le ((neg_le_abs _).trans (abs_coord_le_norm p.2 i)) (norm_nonneg _)

/-- Additivity of `prmVecSum` across `(0, s] ∪ (s, t]` when the norm integral is finite. -/
theorem prmVecSum_Ioc_sub {B : Set Ed} (hB : MeasurableSet B) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) {ω : Measure (ℝ × Ed)}
    (ht_fin : ∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal ‖p.2‖ ∂ω ≠ ∞) :
    prmVecSum (Ioc 0 t ×ˢ B) ω - prmVecSum (Ioc 0 s ×ˢ B) ω = prmVecSum (Ioc s t ×ˢ B) ω := by
  ext i
  have hpart := prmPartLinteg_ne_top_of_norm ht_fin i
  have hunion : Ioc 0 t ×ˢ B = (Ioc 0 s ×ˢ B) ∪ (Ioc s t ×ˢ B) := by
    rw [← union_prod, Ioc_union_Ioc_eq_Ioc hs hst]
  have hdisj : Disjoint (Ioc 0 s ×ˢ B) (Ioc s t ×ˢ B) :=
    Set.disjoint_prod.2 (Or.inl (disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1))
  have hadd_pos : ∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal (max (p.2 i) 0) ∂ω =
      (∫⁻ p in Ioc 0 s ×ˢ B, ENNReal.ofReal (max (p.2 i) 0) ∂ω) +
        ∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal (max (p.2 i) 0) ∂ω := by
    rw [hunion, lintegral_union (measurableSet_Ioc.prod hB) hdisj]
  have hadd_neg : ∫⁻ p in Ioc 0 t ×ˢ B, ENNReal.ofReal (max (-p.2 i) 0) ∂ω =
      (∫⁻ p in Ioc 0 s ×ˢ B, ENNReal.ofReal (max (-p.2 i) 0) ∂ω) +
        ∫⁻ p in Ioc s t ×ˢ B, ENNReal.ofReal (max (-p.2 i) 0) ∂ω := by
    rw [hunion, lintegral_union (measurableSet_Ioc.prod hB) hdisj]
  have hp1 : prmCoordPos (Ioc 0 t ×ˢ B) i ω =
      prmCoordPos (Ioc 0 s ×ˢ B) i ω + prmCoordPos (Ioc s t ×ˢ B) i ω := by
    dsimp [prmCoordPos]
    rw [hadd_pos, ENNReal.toReal_add
      (fun h ↦ hpart.1 (by rw [hadd_pos, h, top_add]))
      (fun h ↦ hpart.1 (by rw [hadd_pos, h, add_top]))]
  have hn1 : prmCoordNeg (Ioc 0 t ×ˢ B) i ω =
      prmCoordNeg (Ioc 0 s ×ˢ B) i ω + prmCoordNeg (Ioc s t ×ˢ B) i ω := by
    dsimp [prmCoordNeg]
    rw [hadd_neg, ENNReal.toReal_add
      (fun h ↦ hpart.2 (by rw [hadd_neg, h, top_add]))
      (fun h ↦ hpart.2 (by rw [hadd_neg, h, add_top]))]
  simp only [PiLp.sub_apply, prmVecSum_apply, prmCoordSum, hp1, hn1]
  ring

/-- Càdlàg regularity of `prmVecCompBand ν B · ω` whenever `ω` has finite jump-norm sums on
`(0, N] × B` for all `N : ℕ`. -/
theorem isCadlag_prmVecCompBand_of_finite (ν : Measure Ed) {B : Set Ed} (hB : MeasurableSet B)
    {ω : Measure (ℝ × Ed)}
    (hfin : ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, ENNReal.ofReal ‖p.2‖ ∂ω < ∞) :
    IsCadlag (fun t : ℝ≥0 ↦ prmVecCompBand ν B (t : ℝ) ω) := by
  have hpart_cad : ∀ (g : Ed → ℝ), Measurable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ ‖y‖) →
      IsCadlag (fun t : ℝ≥0 ↦ (∫⁻ p in Ioc 0 (t : ℝ) ×ˢ B, ENNReal.ofReal (g p.2) ∂ω).toReal) := by
    intro g hg_meas _ hg_le
    let f : ℝ≥0 → ℝ := fun t ↦ (∫⁻ p in Ioc 0 (t : ℝ) ×ˢ B, ENNReal.ofReal (g p.2) ∂ω).toReal
    have hf_fin : ∀ u : ℝ, ∫⁻ p in Ioc 0 u ×ˢ B, ENNReal.ofReal (g p.2) ∂ω ≠ ∞ := by
      intro u
      obtain ⟨n, hn⟩ := exists_nat_ge (max u 0)
      refine ne_top_of_le_ne_top (prmNormLinteg_ne_top_of_le (le_max_left u 0 |>.trans hn) (hfin n))
        (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hg_le p.2))
    have hf_mono : Monotone f := fun s t hst ↦
      ENNReal.toReal_mono (hf_fin (t : ℝ))
        (lintegral_mono_set
          (Set.prod_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.2 hst)) Subset.rfl))
    refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, hf_mono.tendsto_nhdsLT t⟩⟩
    let μ := ω.withDensity fun p ↦ ENNReal.ofReal (g p.2)
    have hμ (u : ℝ) : μ (Ioc 0 u ×ˢ B) = ∫⁻ p in Ioc 0 u ×ˢ B, ENNReal.ofReal (g p.2) ∂ω :=
      withDensity_apply _ (measurableSet_Ioc.prod hB)
    let A (k : ℕ) : Set (ℝ × Ed) := Ioc 0 ((t : ℝ) + ((k : ℝ) + 1)⁻¹) ×ˢ B
    have hfin0 : μ (A 0) ≠ ∞ := by rw [hμ]; exact hf_fin _
    have hinter : ⋂ k : ℕ, A k = Ioc 0 (t : ℝ) ×ˢ B := by
      ext ⟨a, b⟩; simp only [A, mem_iInter, mem_prod, mem_Ioc]
      refine ⟨fun h ↦ ⟨⟨(h 0).1.1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩, (h 0).2⟩,
        fun h k ↦ ⟨⟨h.1.1, h.1.2.trans
          (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])⟩, h.2⟩⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      linarith [(h k).1.2, show ((k : ℝ) + 1)⁻¹ < ε by simpa [one_div] using hk]
    have hlim_μ := tendsto_measure_iInter_atTop (μ := μ) (s := A)
      (fun _ ↦ (measurableSet_Ioc.prod hB).nullMeasurableSet)
      (fun _ _ hkl ↦ Set.prod_mono (Ioc_subset_Ioc_right (by gcongr)) Subset.rfl) ⟨0, hfin0⟩
    rw [hinter] at hlim_μ
    let tk : ℕ → ℝ≥0 := fun k ↦ ⟨(t : ℝ) + ((k : ℝ) + 1)⁻¹, by positivity⟩
    have htk_coe : ∀ k : ℕ, (tk k : ℝ) = (t : ℝ) + ((k : ℝ) + 1)⁻¹ := fun _ ↦ rfl
    have hseq : Tendsto (fun k : ℕ ↦ f (tk k)) atTop (𝓝 (f t)) := by
      have h1 := (ENNReal.continuousAt_toReal (by rw [hμ]; exact hf_fin _)).tendsto.comp hlim_μ
      rw [hμ] at h1
      exact h1.congr fun k ↦ by simp [f, A, hμ, htk_coe]
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hseq.eventually (Metric.ball_mem_nhds _ hε))
    refine ⟨((k : ℝ) + 1)⁻¹, by positivity, fun s (hs : t < s) hdist ↦ ?_⟩
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hs))] at hdist
    have hst_tk : s ≤ tk k := NNReal.coe_le_coe.1 (by rw [htk_coe]; linarith)
    have ht_tk : t ≤ tk k := NNReal.coe_le_coe.1
      (by rw [htk_coe]; linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
    have hb := hk k le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hf_mono ht_tk))] at hb
    change dist (f s) (f t) < ε
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hf_mono hs.le))]
    linarith [hf_mono hst_tk]
  have hcoord_cad : ∀ i : Fin d, IsCadlag (fun t : ℝ≥0 ↦ prmCoordSum (Ioc 0 (t : ℝ) ×ˢ B) i ω) := by
    intro i
    exact (hpart_cad (fun y ↦ max (y i) 0)
      (((EuclideanSpace.proj i).continuous.measurable).max measurable_const)
      (fun _ ↦ le_max_right _ _)
      (fun y ↦ max_le ((le_abs_self _).trans (abs_coord_le_norm y i)) (norm_nonneg y))).sub
      (hpart_cad (fun y ↦ max (-y i) 0)
        ((((EuclideanSpace.proj i).continuous.measurable).neg).max measurable_const)
        (fun _ ↦ le_max_right _ _)
        (fun y ↦ max_le ((neg_le_abs _).trans (abs_coord_le_norm y i)) (norm_nonneg y)))
  have hsum_cad : IsCadlag (fun t : ℝ≥0 ↦ prmVecSum (Ioc 0 (t : ℝ) ×ˢ B) ω) := by
    have hind : ∀ s : Finset (Fin d),
        IsCadlag (fun t : ℝ≥0 ↦ ∑ i ∈ s,
          prmCoordSum (Ioc 0 (t : ℝ) ×ˢ B) i ω • EuclideanSpace.single i (1 : ℝ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [IsCadlag.const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have ha_cad : IsCadlag (fun t : ℝ≥0 ↦
            prmCoordSum (Ioc 0 (t : ℝ) ×ˢ B) a ω • EuclideanSpace.single a (1 : ℝ)) := by
          let L : ℝ →L[ℝ] Ed := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (EuclideanSpace.single a (1 : ℝ))
          refine ⟨fun t ↦ (L.continuous.tendsto _).comp ((hcoord_cad a).1 t), fun t ↦ ?_⟩
          obtain ⟨l, hl⟩ := (hcoord_cad a).2 t
          exact ⟨L l, (L.continuous.tendsto l).comp hl⟩
        exact ha_cad.add ih
    exact hind Finset.univ
  have hdrift_cad : IsCadlag (fun t : ℝ≥0 ↦ (t : ℝ) • ∫ x in B, x ∂ν) :=
    (NNReal.continuous_coe.smul continuous_const).isCadlag
  rw [show (fun t : ℝ≥0 ↦ prmVecCompBand ν B (t : ℝ) ω) =
      fun t : ℝ≥0 ↦ prmVecSum (Ioc 0 (t : ℝ) ×ˢ B) ω - (t : ℝ) • ∫ x in B, x ∂ν from
    funext fun t ↦ by simp [prmVecCompBand]]
  exact hsum_cad.sub hdrift_cad

/-- Under `smallJumpPrmLaw ν`, if `‖x‖` is integrable on `B`, then `ω`-integrals of `‖p.2‖` on
`(0, N] × B` are almost surely finite for all `N : ℕ`. -/
theorem ae_finite_prmNormBand {ν : Measure Ed} [SigmaFinite ν] {B : Set Ed}
    (hB : MeasurableSet B) (hBint : IntegrableOn (fun x : Ed ↦ ‖x‖) B ν) :
    ∀ᵐ ω ∂smallJumpPrmLaw ν,
      ∀ n : ℕ, ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, ENNReal.ofReal ‖p.2‖ ∂ω < ∞ := by
  rw [ae_all_iff]; intro n
  have hm := measurable_prmLintegFun
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_snd))
    ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) n)).prod hB)
  refine ae_lt_top hm (ne_of_lt ?_)
  let g : ℝ × Ed → ℝ≥0∞ := (Ioc (0 : ℝ) n ×ˢ B).indicator fun p ↦ ENNReal.ofReal ‖p.2‖
  have hg : Measurable g :=
    (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_snd)).indicator
      (measurableSet_Ioc.prod hB)
  rw [smallJumpPrmLaw_def,
    show (fun ω : Measure (ℝ × Ed) ↦ ∫⁻ p in Ioc (0 : ℝ) n ×ˢ B, ENNReal.ofReal ‖p.2‖ ∂ω) =
      fun ω ↦ ∫⁻ p, g p ∂ω from
        funext fun ω ↦ (lintegral_indicator (measurableSet_Ioc.prod hB) _).symm,
    ← Measure.lintegral_join hg.aemeasurable, Measure.join_poissonLaw,
    lintegral_indicator (measurableSet_Ioc.prod hB), smallJumpIntensity_def,
    ← Measure.prod_restrict, lintegral_prod (fun p : ℝ × Ed ↦ ENNReal.ofReal ‖p.2‖) (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero]
  rw [mul_comm, ← ofReal_integral_eq_lintegral_ofReal hBint (ae_of_all _ fun _ ↦ norm_nonneg _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Exact compound Poisson marginal law of `prmVecSum (Ioc s t ×ˢ B)` on `Ed`. -/
theorem hasLaw_prmVecSum_Ioc {ν : Measure Ed} [SigmaFinite ν] {B : Set Ed}
    (hB : MeasurableSet B) (hBfin : ν B < ∞) {s t : ℝ} (hs : 0 ≤ s) :
    let μ : Measure Ed := ENNReal.ofReal (t - s) • ν.restrict B
    HasLaw (prmVecSum (Ioc s t ×ˢ B))
      (compoundPoissonMeasure (μ univ).toNNReal (ProbabilityTheory.cond μ univ))
      (smallJumpPrmLaw ν) := by
  intro μ
  let A : Set (ℝ × Ed) := Ioc s t ×ˢ B
  have hA : MeasurableSet A := measurableSet_Ioc.prod hB
  have hmap_int : ((smallJumpIntensity ν).restrict A).map Prod.snd = μ := by
    ext E hE
    rw [Measure.map_apply measurable_snd hE,
      show Prod.snd ⁻¹' E = (univ : Set ℝ) ×ˢ E by ext p; simp,
      Measure.restrict_apply (MeasurableSet.univ.prod hE), Set.prod_inter_prod, univ_inter,
      smallJumpIntensity_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hs)),
      Real.volume_Ioc, smul_apply, smul_eq_mul, Measure.restrict_apply hE]
  have hμfin : μ univ < ∞ := by
    simpa [μ] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
  have hPRM_snd : IsPoissonRandomMeasure (smallJumpPrmLaw ν)
      (fun ω ↦ (ω.restrict A).map Prod.snd) μ := by
    rw [← hmap_int]
    exact ((isPRM_smallJumpPrmLaw ν).restrict hA).map measurable_snd
  let evalMeasure : Measure Ed → Ed := fun ξ ↦
    ∑ i : Fin d, ((∫⁻ y, ENNReal.ofReal (max (y i) 0) ∂ξ).toReal -
      (∫⁻ y, ENNReal.ofReal (max (-y i) 0) ∂ξ).toReal) • EuclideanSpace.single i (1 : ℝ)
  have hm_pos (i : Fin d) : Measurable fun y : Ed ↦ ENNReal.ofReal (max (y i) 0) :=
    (((EuclideanSpace.proj i).continuous.measurable).max measurable_const).ennreal_ofReal
  have hm_neg (i : Fin d) : Measurable fun y : Ed ↦ ENNReal.ofReal (max (-y i) 0) :=
    (((((EuclideanSpace.proj i).continuous.measurable).neg).max measurable_const).ennreal_ofReal)
  have hm_eval : Measurable evalMeasure :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (((Measure.measurable_lintegral (hm_pos i)).ennreal_toReal).sub
        ((Measure.measurable_lintegral (hm_neg i)).ennreal_toReal)).smul_const _
  have hcomp_eq : prmVecSum A =
      evalMeasure ∘ fun ω : Measure (ℝ × Ed) ↦ (ω.restrict A).map Prod.snd := by
    ext ω i
    simp only [comp_apply, prmVecSum_apply, prmCoordSum, prmCoordPos, prmCoordNeg, evalMeasure,
      sum_apply_ed, PiLp.smul_apply, single_apply_ed, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [lintegral_map (hm_pos i) measurable_snd, lintegral_map (hm_neg i) measurable_snd]
  rw [hcomp_eq]
  by_cases hμ0 : μ univ = 0
  · rw [hμ0, ENNReal.toNNReal_zero, TauCeti.Probability.compoundPoissonMeasure_zero]
    have h0 := hPRM_snd.hasLaw MeasurableSet.univ (by simp [hμ0])
    rw [hμ0, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at h0
    exact hasLaw_dirac_of_ae_eq (((ae_map_iff h0.aemeasurable (measurableSet_singleton 0)).1
      (by rw [h0.map_eq]; simp)).mono fun ω hω ↦ by
        have hzero : (ω.restrict A).map Prod.snd = 0 := Measure.measure_univ_eq_zero.1 hω
        ext i; simp [evalMeasure, hzero])
  · have : IsFiniteMeasure μ := ⟨hμfin⟩
    have : IsProbabilityMeasure (ProbabilityTheory.cond μ univ) := cond_isProbabilityMeasure hμ0
    have hPRM_fin : IsPoissonRandomMeasure
        (finitePoissonLaw (μ univ).toNNReal (ProbabilityTheory.cond μ univ)) id μ := by
      have hsmul : ((μ univ).toNNReal : ℝ≥0∞) • ProbabilityTheory.cond μ univ = μ := by
        rw [ProbabilityTheory.cond, Measure.restrict_univ, smul_smul,
          ENNReal.coe_toNNReal hμfin.ne, ENNReal.mul_inv_cancel hμ0 hμfin.ne, one_smul]
      simpa only [hsmul] using TauCeti.Probability.isPoissonRandomMeasure_finitePoissonLaw
        (μ univ).toNNReal (ProbabilityTheory.cond μ univ)
    have heval_fin : HasLaw evalMeasure
        (compoundPoissonMeasure (μ univ).toNNReal (ProbabilityTheory.cond μ univ))
        (finitePoissonLaw (μ univ).toNNReal (ProbabilityTheory.cond μ univ)) := by
      have hm_sum : Measurable (fun p : ℕ × (ℕ → Ed) ↦
          ∑ j ∈ Finset.range p.1, Measure.dirac (p.2 j)) :=
        measurable_from_prod_countable_right fun n ↦
          Finset.measurable_sum (Finset.range n) fun j _ ↦
            Measure.measurable_dirac.comp (measurable_pi_apply j)
      refine ⟨hm_eval.aemeasurable, ?_⟩
      rw [TauCeti.Probability.finitePoissonLaw_eq_map_prod_infinitePi,
        Measure.map_map hm_eval hm_sum,
        Measure.map_congr (g := fun p : ℕ × (ℕ → Ed) ↦ ∑ j ∈ Finset.range p.1, p.2 j) ?_,
        TauCeti.Probability.map_sum_range_prod_poissonMeasure]
      refine ae_of_all _ fun ⟨n, x⟩ ↦ ?_
      ext i
      have hlin_dirac : ∀ (f : Ed → ℝ), Measurable f → (∀ y, 0 ≤ f y) →
          (∫⁻ y, ENNReal.ofReal (f y) ∂(∑ j ∈ Finset.range n, Measure.dirac (x j))).toReal =
            ∑ j ∈ Finset.range n, f (x j) := by
        intro f hf hfn
        have hsum : ∫⁻ y, ENNReal.ofReal (f y) ∂(∑ j ∈ Finset.range n, Measure.dirac (x j)) =
            ∑ j ∈ Finset.range n, ENNReal.ofReal (f (x j)) := by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure,
              lintegral_dirac' _ hf.ennreal_ofReal, ih]
        rw [hsum, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
        exact Finset.sum_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (hfn (x j))
      have hp := hlin_dirac (fun y ↦ max (y i) 0)
        (((EuclideanSpace.proj i).continuous.measurable).max measurable_const)
        (fun _ ↦ le_max_right _ _)
      have hn := hlin_dirac (fun y ↦ max (-y i) 0)
        ((((EuclideanSpace.proj i).continuous.measurable).neg).max measurable_const)
        (fun _ ↦ le_max_right _ _)
      simp only [comp_apply, evalMeasure, sum_apply_ed, PiLp.smul_apply,
        single_apply_ed, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hp, hn, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ max_zero_sub_max_neg_zero_eq_self (x j i)
    exact ((hPRM_snd.identDistrib hPRM_fin).symm.comp hm_eval).hasLaw heval_fin

/-- Characteristic function of `prmVecSum (Ioc s t ×ˢ B)` on `Ed`. -/
theorem charFun_map_prmVecSum_Ioc {ν : Measure Ed} [SigmaFinite ν] {B : Set Ed}
    (hB : MeasurableSet B) (hBfin : ν B < ∞) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ξ : Ed) :
    charFun ((smallJumpPrmLaw ν).map (prmVecSum (Ioc s t ×ˢ B))) ξ =
      Complex.exp ((t - s : ℝ) * ∫ x in B, (Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I) - 1) ∂ν) := by
  let μ : Measure Ed := ENNReal.ofReal (t - s) • ν.restrict B
  have : IsFiniteMeasure μ :=
    ⟨by simpa [μ] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin⟩
  rw [(hasLaw_prmVecSum_Ioc hB hBfin hs (t := t)).map_eq,
    TauCeti.Probability.charFun_compoundPoissonMeasure_cond μ ξ]
  congr 1
  simp [μ, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 hst), Complex.real_smul]

/-- Mean and coordinate variance of `prmVecSum (Ioc s t ×ˢ B)` under `smallJumpPrmLaw ν`. -/
theorem prmVecSum_Ioc_moments {ν : Measure Ed} [SigmaFinite ν] {B : Set Ed}
    (hB : MeasurableSet B) (hBfin : ν B < ∞) (hBint : IntegrableOn (fun x : Ed ↦ x) B ν)
    (hBsq : IntegrableOn (fun x : Ed ↦ ‖x‖ ^ 2) B ν)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (prmVecSum (Ioc s t ×ˢ B)) (smallJumpPrmLaw ν) ∧
      (∫ ω, prmVecSum (Ioc s t ×ˢ B) ω ∂smallJumpPrmLaw ν = (t - s) • ∫ x in B, x ∂ν) ∧
      MemLp (prmVecSum (Ioc s t ×ˢ B)) 2 (smallJumpPrmLaw ν) ∧
      ∀ i : Fin d,
        variance (fun ω ↦ prmVecSum (Ioc s t ×ˢ B) ω i) (smallJumpPrmLaw ν) =
          (t - s) * ∫ x in B, (x i) ^ 2 ∂ν := by
  let μ : Measure Ed := ENNReal.ofReal (t - s) • ν.restrict B
  have hμfin : μ univ < ∞ := by simpa [μ] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
  have : IsFiniteMeasure μ := ⟨hμfin⟩
  have hlaw := hasLaw_prmVecSum_Ioc hB hBfin hs (t := t)
  by_cases hμ0 : μ univ = 0
  · have hlaw0 : HasLaw (prmVecSum (Ioc s t ×ˢ B)) (Measure.dirac 0) (smallJumpPrmLaw ν) := by
      simpa [μ, hμ0] using hlaw
    have hae0 : prmVecSum (Ioc s t ×ˢ B) =ᵐ[smallJumpPrmLaw ν] fun _ ↦ (0 : Ed) :=
      (ae_map_iff hlaw0.aemeasurable (measurableSet_singleton 0)).1 (by rw [hlaw0.map_eq]; simp)
    have hμ_zero : μ = 0 := Measure.measure_univ_eq_zero.1 hμ0
    have hint_zero : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Ed → E),
        (t - s) • ∫ x in B, f x ∂ν = 0 := by
      intro E _ _ f
      have h1 : ∫ x, f x ∂μ = (t - s) • ∫ x in B, f x ∂ν := by
        simp [μ, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 hst)]
      rw [← h1, hμ_zero, integral_zero_measure]
    refine ⟨(integrable_const (0 : Ed)).congr hae0.symm, ?_, (memLp_const (0 : Ed)).ae_eq hae0.symm,
      fun i ↦ ?_⟩
    · rw [integral_congr_ae hae0, integral_zero, hint_zero (fun x : Ed ↦ x)]
    · have haei : (fun ω ↦ prmVecSum (Ioc s t ×ˢ B) ω i) =ᵐ[smallJumpPrmLaw ν] 0 :=
        hae0.mono fun ω hω ↦ by simp [hω]
      rw [variance_congr haei, variance_zero]
      simpa [smul_eq_mul] using (hint_zero fun x : Ed ↦ (x i) ^ 2).symm
  · have : IsProbabilityMeasure (ProbabilityTheory.cond μ univ) := cond_isProbabilityMeasure hμ0
    have hcond_sc : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Ed → E),
        ((μ univ).toNNReal : ℝ) • ∫ x, g x ∂(ProbabilityTheory.cond μ univ) =
          (t - s) • ∫ x in B, g x ∂ν := by
      intro E _ _ g
      rw [ENNReal.coe_toNNReal_eq_toReal, ProbabilityTheory.cond, Measure.restrict_univ,
        integral_smul_measure, ENNReal.toReal_inv, smul_smul,
        mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hμ0, hμfin.ne⟩), one_smul]
      simp [μ, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.2 hst)]
    have hQ1 : Integrable id (ProbabilityTheory.cond μ univ) := by
      rw [ProbabilityTheory.cond, Measure.restrict_univ]
      exact (hBint.smul_measure ENNReal.ofReal_ne_top).smul_measure (ENNReal.inv_ne_top.2 hμ0)
    have hQ2 : MemLp id 2 (ProbabilityTheory.cond μ univ) := by
      rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, ProbabilityTheory.cond,
        Measure.restrict_univ]
      exact (hBsq.smul_measure ENNReal.ofReal_ne_top).smul_measure (ENNReal.inv_ne_top.2 hμ0)
    have hm1 := hlaw.map_eq ▸
      TauCeti.Probability.integrable_id_compoundPoissonMeasure hQ1 (μ univ).toNNReal
    have hm2 := hlaw.map_eq ▸
      TauCeti.Probability.memLp_two_id_compoundPoissonMeasure hQ2 (μ univ).toNNReal
    refine ⟨(integrable_map_measure hm1.aestronglyMeasurable hlaw.aemeasurable).1 hm1, ?_,
      (memLp_map_measure_iff hm2.aestronglyMeasurable hlaw.aemeasurable).1 hm2, fun i ↦ ?_⟩
    · rw [TauCeti.Probability.integral_of_hasLaw_compoundPoissonMeasure hQ1 hlaw]
      exact hcond_sc fun x : Ed ↦ x
    · let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
      have hLi_Q : MemLp Li 2 (ProbabilityTheory.cond μ univ) := Li.comp_memLp' hQ2
      have hLi_cp : MemLp Li 2
          (compoundPoissonMeasure (μ univ).toNNReal (ProbabilityTheory.cond μ univ)) :=
        TauCeti.Probability.memLp_continuousLinearMap_compoundPoissonMeasure
          (by simp) Li hLi_Q (μ univ).toNNReal
      have hvar_map : variance (fun ω ↦ prmVecSum (Ioc s t ×ˢ B) ω i) (smallJumpPrmLaw ν) =
          variance Li
            (compoundPoissonMeasure (μ univ).toNNReal (ProbabilityTheory.cond μ univ)) := by
        rw [← hlaw.map_eq, variance_map Li.continuous.measurable.aemeasurable hlaw.aemeasurable]
        rfl
      rw [hvar_map, ← covariance_self hLi_cp.aemeasurable,
        TauCeti.Probability.covariance_compoundPoissonMeasure Li Li hLi_Q hLi_Q (μ univ).toNNReal]
      have hsq_eq : (∫ x, Li x * Li x ∂(ProbabilityTheory.cond μ univ)) =
          ∫ x, (x i) ^ 2 ∂(ProbabilityTheory.cond μ univ) :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [Li]; ring)
      rw [hsq_eq]
      simpa [smul_eq_mul] using hcond_sc fun x : Ed ↦ (x i) ^ 2

/-- Mean `0` and exact coordinate and vector $L^2$ second moments for `prmVecCompBand ν B t`. -/
theorem prmVecCompBand_moments {ν : Measure Ed} [SigmaFinite ν] {B : Set Ed}
    (hB : MeasurableSet B) (hBfin : ν B < ∞) (hBint : IntegrableOn (fun x : Ed ↦ x) B ν)
    (hBsq : IntegrableOn (fun x : Ed ↦ ‖x‖ ^ 2) B ν) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (prmVecCompBand ν B t) (smallJumpPrmLaw ν) ∧
      (∫ ω, prmVecCompBand ν B t ω ∂smallJumpPrmLaw ν = 0) ∧
      MemLp (prmVecCompBand ν B t) 2 (smallJumpPrmLaw ν) ∧
      (∀ i : Fin d,
        ∫ ω, (prmVecCompBand ν B t ω i) ^ 2 ∂smallJumpPrmLaw ν =
          t * ∫ x in B, (x i) ^ 2 ∂ν) ∧
      ∫ ω, ‖prmVecCompBand ν B t ω‖ ^ 2 ∂smallJumpPrmLaw ν = t * ∫ x in B, ‖x‖ ^ 2 ∂ν := by
  have hm := prmVecSum_Ioc_moments hB hBfin hBint hBsq le_rfl ht
  rw [sub_zero] at hm
  have hcb : prmVecCompBand ν B t =
      fun ω ↦ prmVecSum (Ioc 0 t ×ˢ B) ω - t • ∫ x in B, x ∂ν :=
    funext fun ω ↦ by simp [prmVecCompBand, ht]
  have hint : Integrable (prmVecCompBand ν B t) (smallJumpPrmLaw ν) :=
    hcb ▸ hm.1.sub (integrable_const _)
  have hmean : ∫ ω, prmVecCompBand ν B t ω ∂smallJumpPrmLaw ν = 0 := by
    rw [hcb, integral_sub hm.1 (integrable_const _), hm.2.1, integral_const, probReal_univ,
      one_smul, sub_self]
  have hmem2 : MemLp (prmVecCompBand ν B t) 2 (smallJumpPrmLaw ν) :=
    hcb ▸ hm.2.2.1.sub (memLp_const _)
  have hcoord : ∀ i : Fin d,
      ∫ ω, (prmVecCompBand ν B t ω i) ^ 2 ∂smallJumpPrmLaw ν = t * ∫ x in B, (x i) ^ 2 ∂ν := by
    intro i
    let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
    have hmean_i : ∫ ω, prmVecSum (Ioc 0 t ×ˢ B) ω i ∂smallJumpPrmLaw ν =
        t * ∫ x in B, x i ∂ν := by
      have hc1 := Li.integral_comp_comm hm.1
      have hc2 := Li.integral_comp_comm hBint
      dsimp [Li] at hc1 hc2
      rw [hc1, hm.2.1, PiLp.smul_apply, smul_eq_mul, ← hc2]
    have hLi_mem : MemLp (fun ω ↦ prmVecSum (Ioc 0 t ×ˢ B) ω i) 2 (smallJumpPrmLaw ν) :=
      Li.comp_memLp' hm.2.2.1
    rw [show (fun ω ↦ (prmVecCompBand ν B t ω i) ^ 2) = fun ω ↦
        (prmVecSum (Ioc 0 t ×ˢ B) ω i -
          ∫ u, prmVecSum (Ioc 0 t ×ˢ B) u i ∂smallJumpPrmLaw ν) ^ 2 from
      funext fun ω ↦ by
        have hc2 := Li.integral_comp_comm hBint
        dsimp [Li] at hc2
        rw [hmean_i]
        simp [prmVecCompBand, ht, ← hc2],
      ← variance_eq_integral hLi_mem.aemeasurable]
    exact hm.2.2.2 i
  refine ⟨hint, hmean, hmem2, hcoord, ?_⟩
  have hnorm_eq : ∀ y : Ed, ‖y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := fun y ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  simp_rw [hnorm_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
        let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
        exact (show MemLp (fun ω ↦ prmVecCompBand ν B t ω i) 2 _ from
          Li.comp_memLp' hmem2).integrable_sq,
    Finset.sum_congr rfl fun i _ ↦ hcoord i, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun i _ ↦ by
      have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.2 hBfin.ne
      let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (show MemLp (fun x : Ed ↦ x i) 2 (ν.restrict B) from Li.comp_memLp'
        ((memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 hBsq)).integrable_sq]

private lemma measurable_restrict_Ioc_univ_ed (t : ℝ) :
    Measurable fun ω : Measure (ℝ × Ed) ↦ ω.restrict (Ioc 0 t ×ˢ univ) :=
  Measure.measurable_measure.2 fun U hU ↦ by
    simpa [Measure.restrict_apply hU] using
      Measure.measurable_coe (hU.inter (measurableSet_Ioc.prod .univ))

private def prmVecFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Measure (ℝ × Ed))) where
  seq t := .comap (fun ω : Measure (ℝ × Ed) ↦ ω.restrict (Ioc 0 (t : ℝ) ×ˢ univ)) inferInstance
  mono' s t hst := by
    have hcomp : (fun ω : Measure (ℝ × Ed) ↦ ω.restrict (Ioc 0 (s : ℝ) ×ˢ univ)) =
        (fun μ ↦ μ.restrict (Ioc 0 (s : ℝ) ×ˢ univ)) ∘
          (fun ω : Measure (ℝ × Ed) ↦ ω.restrict (Ioc 0 (t : ℝ) ×ˢ univ)) := by
      ext ω; simp only [comp_apply, Measure.restrict_restrict (measurableSet_Ioc.prod .univ)]
      congr 2; ext ⟨a, b⟩; simp only [mem_inter_iff, mem_prod, mem_Ioc, mem_univ, and_true]
      exact ⟨fun h ↦ ⟨h, ⟨h.1, h.2.trans hst⟩⟩, fun h ↦ h.1⟩
    dsimp only; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_restrict_Ioc_univ_ed s).comap_le
  le' t := (measurable_restrict_Ioc_univ_ed t).comap_le

theorem prmCoordSum_restrict_Ioc_prod {B : Set Ed} (hB : MeasurableSet B) (s t : ℝ)
    (i : Fin d) (ω : Measure (ℝ × Ed)) :
    prmCoordSum (univ ×ˢ B) i (ω.restrict (Ioc s t ×ˢ univ)) = prmCoordSum (Ioc s t ×ˢ B) i ω := by
  have hres : (ω.restrict (Ioc s t ×ˢ univ)).restrict (univ ×ˢ B) = ω.restrict (Ioc s t ×ˢ B) := by
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod hB), Set.prod_inter_prod, univ_inter,
      inter_univ]
  simp only [prmCoordSum, prmCoordPos, prmCoordNeg, hres]

theorem prmVecSum_restrict_Ioc_prod {B : Set Ed} (hB : MeasurableSet B) (s t : ℝ)
    (ω : Measure (ℝ × Ed)) :
    prmVecSum (univ ×ˢ B) (ω.restrict (Ioc s t ×ˢ univ)) = prmVecSum (Ioc s t ×ˢ B) ω := by
  ext i
  simp [prmCoordSum_restrict_Ioc_prod hB s t i ω]

/-- **Doob's weak $L^2$ maximal inequality** for each coordinate of `prmVecCompBand ν B`. -/
theorem doob_prmCoordCompBand {ν : Measure Ed} [SigmaFinite ν] {B : Set Ed}
    (hB : MeasurableSet B) (hBfin : ν B < ∞)
    (hBnorm : IntegrableOn (fun x : Ed ↦ ‖x‖) B ν)
    (hBint : IntegrableOn (fun x : Ed ↦ x) B ν)
    (hBsq : IntegrableOn (fun x : Ed ↦ ‖x‖ ^ 2) B ν)
    (i : Fin d) (T : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    smallJumpPrmLaw ν {ω | ∃ t : ℝ≥0, t ≤ T ∧ η < |prmVecCompBand ν B (t : ℝ) ω i|} ≤
      ENNReal.ofReal (((T : ℝ) * ∫ x in B, (x i) ^ 2 ∂ν) / η ^ 2) := by
  let P := smallJumpPrmLaw ν
  let Z (t : ℝ≥0) (ω : Measure (ℝ × Ed)) : ℝ := prmVecCompBand ν B (t : ℝ) ω i
  have hZ_F (t : ℝ≥0) : StronglyMeasurable[prmVecFiltration t] (Z t) := by
    have heq : Z t = (fun μ : Measure (ℝ × Ed) ↦
        prmCoordSum (univ ×ˢ B) i μ - (t : ℝ) * (∫ x in B, x ∂ν) i) ∘
        (fun ω : Measure (ℝ × Ed) ↦ ω.restrict (Ioc 0 (t : ℝ) ×ˢ univ)) := by
      ext ω
      simp [Z, prmVecCompBand, prmCoordSum_restrict_Ioc_prod hB]
    rw [heq]
    exact (((measurable_prmCoordSum (MeasurableSet.univ.prod hB) i).sub measurable_const).comp
      (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hZ_L2 (t : ℝ≥0) : MemLp (Z t) 2 P := by
    let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
    exact Li.comp_memLp' (prmVecCompBand_moments hB hBfin hBint hBsq (NNReal.coe_nonneg t)).2.2.1
  have hsubm : Submartingale (fun t ω ↦ (Z t ω) ^ 2) prmVecFiltration P := by
    refine submartingale_of_setIntegral_le (fun t ↦ (hZ_F t).pow 2)
      (fun t ↦ (hZ_L2 t).integrable_sq) fun s t hst U hU ↦ ?_
    let Δ (ω : Measure (ℝ × Ed)) : ℝ :=
      prmCoordSum (Ioc (s : ℝ) (t : ℝ) ×ˢ B) i ω - ((t : ℝ) - (s : ℝ)) * (∫ x in B, x ∂ν) i
    have hΔ_ae : (fun ω ↦ Z t ω - Z s ω) =ᵐ[P] Δ := by
      filter_upwards [ae_finite_prmNormBand hB hBnorm] with ω hω
      obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
      have hsub := congrArg (fun v : Ed ↦ v i)
        (prmVecSum_Ioc_sub hB (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hst)
          (prmNormLinteg_ne_top_of_le hn (hω n)))
      simp only [Z, Δ, prmVecCompBand, NNReal.coe_nonneg, ↓reduceIte, PiLp.sub_apply,
        PiLp.smul_apply, prmVecSum_apply, smul_eq_mul] at hsub ⊢
      linarith
    have hm_st := prmVecSum_Ioc_moments hB hBfin hBint hBsq
      (NNReal.coe_nonneg s) (NNReal.coe_le_coe.2 hst)
    let Li : Ed →L[ℝ] ℝ := EuclideanSpace.proj i
    have hΔ_L2 : MemLp Δ 2 P :=
      show MemLp (fun ω ↦ prmCoordSum (Ioc (s : ℝ) (t : ℝ) ×ˢ B) i ω -
        ((t : ℝ) - (s : ℝ)) * (∫ x in B, x ∂ν) i) 2 P from
        ((Li.comp_memLp' hm_st.2.2.1).ae_eq
          (ae_of_all _ fun ω ↦ prmVecSum_apply _ ω i)).sub (memLp_const _)
    have hΔ_mean : ∫ ω, Δ ω ∂P = 0 := by
      have hc1 := Li.integral_comp_comm hm_st.1
      dsimp [Li] at hc1
      have hLi_int : Integrable (fun ω ↦ prmCoordSum (Ioc (s : ℝ) (t : ℝ) ×ˢ B) i ω) P :=
        (Li.integrable_comp hm_st.1).congr (ae_of_all _ fun ω ↦ prmVecSum_apply _ ω i)
      simp only [Δ]
      rw [integral_sub hLi_int (integrable_const _),
        show (fun ω ↦ prmCoordSum (Ioc (s : ℝ) (t : ℝ) ×ˢ B) i ω) =
          fun ω ↦ prmVecSum (Ioc (s : ℝ) (t : ℝ) ×ˢ B) ω i from
            funext fun ω ↦ (prmVecSum_apply _ ω i).symm,
        hc1, hm_st.2.1, PiLp.smul_apply, smul_eq_mul, integral_const, probReal_univ, one_smul,
        sub_self]
    have hΔ_ind : IndepFun (U.indicator (Z s)) Δ P := by
      have hdisj : Disjoint (Ioc (0 : ℝ) (s : ℝ)) (Ioc (s : ℝ) (t : ℝ)) :=
        disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
      have hInd2 : IndepFun
          (fun ω : Measure (ℝ × Ed) ↦ ω.restrict (Ioc 0 (s : ℝ) ×ˢ univ)) Δ P := by
        rw [show Δ = (fun μ : Measure (ℝ × Ed) ↦
            prmCoordSum (univ ×ˢ B) i μ - ((t : ℝ) - (s : ℝ)) * (∫ x in B, x ∂ν) i) ∘
            (fun ω : Measure (ℝ × Ed) ↦ ω.restrict (Ioc (s : ℝ) (t : ℝ) ×ˢ univ)) from
          funext fun ω ↦ by simp only [Δ, comp_apply, prmCoordSum_restrict_Ioc_prod hB]]
        exact ((isPRM_smallJumpPrmLaw ν).indepFun_restrict (measurableSet_Ioc.prod .univ)
          (measurableSet_Ioc.prod .univ) (Set.disjoint_prod.2 (Or.inl hdisj))).comp measurable_id
          ((measurable_prmCoordSum (MeasurableSet.univ.prod hB) i).sub measurable_const)
      exact indep_of_indep_of_le_left hInd2 ((hZ_F s).indicator hU).measurable.comap_le
    have hcross : ∫ ω in U, Z s ω * Δ ω ∂P = 0 := by
      rw [← integral_indicator (prmVecFiltration.le s U hU),
        show U.indicator (fun ω ↦ Z s ω * Δ ω) = U.indicator (Z s) * Δ from
          funext fun ω ↦ by by_cases h : ω ∈ U <;> simp [h],
        hΔ_ind.integral_mul_eq_mul_integral
          (((hZ_L2 s).integrable one_le_two).indicator
            (prmVecFiltration.le s U hU)).aestronglyMeasurable
          (hΔ_L2.integrable one_le_two).aestronglyMeasurable,
        hΔ_mean, mul_zero]
    have h1i : IntegrableOn (fun ω ↦ (Z s ω) ^ 2) U P := (hZ_L2 s).integrable_sq.integrableOn
    have h2i : IntegrableOn (fun ω ↦ 2 * (Z s ω * Δ ω)) U P :=
      (((hZ_L2 s).integrable_mul hΔ_L2).const_mul 2).integrableOn
    have h12i : IntegrableOn (fun ω ↦ (Z s ω) ^ 2 + 2 * (Z s ω * Δ ω)) U P := h1i.add h2i
    have hle : ∫ ω in U, (Z s ω) ^ 2 ∂P ≤ ∫ ω in U, (Z s ω + Δ ω) ^ 2 ∂P := by
      rw [show (fun ω ↦ (Z s ω + Δ ω) ^ 2) =
          fun ω ↦ (Z s ω ^ 2 + 2 * (Z s ω * Δ ω)) + Δ ω ^ 2 from funext fun ω ↦ by ring,
        integral_add (μ := P.restrict U) h12i hΔ_L2.integrable_sq.integrableOn,
        integral_add h1i h2i, integral_const_mul, hcross, mul_zero, add_zero]
      linarith [setIntegral_nonneg (μ := P) (prmVecFiltration.le s U hU) fun ω _ ↦ sq_nonneg (Δ ω)]
    exact hle.trans_eq (integral_congr_ae ((ae_restrict_of_ae hΔ_ae).mono fun ω hω ↦ by
      dsimp only at hω ⊢
      rw [show Z t ω = Z s ω + Δ ω by linarith]))
  have hcont : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u : ℝ≥0 ↦ (Z u ω) ^ 2) (Ioi t) t := by
    filter_upwards [ae_finite_prmNormBand hB hBnorm] with ω hω t _
    have hcad := isCadlag_prmVecCompBand_of_finite ν hB hω
    exact (((EuclideanSpace.proj i).continuous.tendsto _).comp (hcad.1 t)).pow 2
  let ε : ℝ≥0 := ⟨η ^ 2, sq_nonneg η⟩
  have hε_coe : (ε : ℝ) = η ^ 2 := rfl
  have hmax := hsubm.mul_measure_exists_le_lt_le (fun _ _ ↦ sq_nonneg _) hcont ε
  have hset : {ω | ∃ t : ℝ≥0, t ≤ T ∧ η < |Z t ω|} =
      {ω | ∃ t ≤ T, (ε : ℝ) < (Z t ω) ^ 2} := by
    ext ω; simp only [mem_ofPred_eq, hε_coe]
    exact ⟨fun ⟨t, ht, hgt⟩ ↦ ⟨t, ht, by nlinarith [sq_abs (Z t ω), abs_nonneg (Z t ω)]⟩,
      fun ⟨t, ht, hgt⟩ ↦ ⟨t, ht, by
        by_contra hle; push Not at hle; nlinarith [sq_abs (Z t ω), abs_nonneg (Z t ω)]⟩⟩
  have hmom := (prmVecCompBand_moments hB hBfin hBint hBsq (NNReal.coe_nonneg T)).2.2.2.1 i
  rw [hset]
  have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast sq_pos_of_pos hη
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg T)
      (integral_nonneg fun _ ↦ sq_nonneg _)),
    ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hη),
    show ENNReal.ofReal (η ^ 2) = (ε : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := ε)]
  change P {ω | ∃ t ≤ T, (ε : ℝ) < Z t ω ^ 2} ≤
    ENNReal.ofReal ((T : ℝ) * ∫ x in B, (x i) ^ 2 ∂ν) / (ε : ℝ≥0∞)
  rw [ENNReal.le_div_iff_mul_le (Or.inl hε_pos.ne') (Or.inl ENNReal.coe_ne_top), mul_comm]
  exact hmax.trans_eq (by rw [hmom])

end PrmBandProcess


end Papers.arxiv_2410_18614
