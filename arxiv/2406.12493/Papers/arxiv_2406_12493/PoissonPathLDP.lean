module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.PoissonTightness
public import Papers.arxiv_2406_12493.PoissonRateGoodness

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Separation.Regular
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.LargeDeviations.Contraction

/-!
# Path-Space Poisson Sanov Large Deviation Principle (`Theorem Sanov`)

Unconditional proof of the Skorokhod $J_1$ path-space large deviation principle at speed $N^{-1}$
for a single rescaled unit-rate Poisson process and for $M$ independent rescaled unit-rate Poisson
processes in Section 4 of Barbet, MacLaurin, and Silverstein (`arXiv:2406.12493v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `hasWeakLDP_scaledPoissonLawOne`: weak LDP on `MonotoneCadlagHalfLine` with rate
  `poissonRateOne`.
- `hasLDP_scaledPoissonLawOne`: full LDP on `MonotoneCadlagHalfLine` with rate `poissonRateOne`,
  upgraded via `isExponentiallyTight_scaledPoissonLawOne`.
- `hasLDP_scaledPoissonLaw`: full $M$-channel LDP on `Fin M → MonotoneCadlagHalfLine` with rate
  `poissonRate` by product tensorization and `Fin.cons` contraction.
- `theorem_sanov`: combined LDP and good rate function theorem matching `\label{Theorem Sanov}`.

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`), Section 4.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2406_12493

private lemma tendsto_invSpeedReal_nat_zero :
    Tendsto (fun N : ℕ ↦ invSpeedReal (N : ℝ)) atTop (𝓝 0) :=
  tendsto_invSpeedReal_zero.comp tendsto_natCast_atTop_atTop

private lemma eventually_invSpeedReal_nat_pos :
    ∀ᶠ N : ℕ in atTop, 0 < invSpeedReal (N : ℝ) :=
  (eventually_ge_atTop 1).mono fun _ hN ↦ invSpeedReal_pos (Nat.cast_pos.mpr hN)

/-! ### 1. Partition Continuity Approximation and Increment Rate Matching -/

private lemma exists_seq_continuousAt_ge (x : ProbabilityTheory.SkorokhodSpace ℝ) (t : ℝ≥0) :
    ∃ seq : ℕ → ℝ≥0,
      (∀ m : ℕ, ContinuousAt x (seq m) ∧ t ≤ seq m) ∧
      Tendsto seq atTop (𝓝 t) := by
  let D : Set ℝ≥0 := {r : ℝ≥0 | ContinuousAt x r}
  have hDc : Dᶜ.Countable := countable_not_continuousAt_of_isCadlag x.isCadlag
  have hmem : ∀ m : ℕ, (Set.Ioo t (t + 1 / ((m : ℝ≥0) + 1)) \ Dᶜ).Nonempty := by
    intro m
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hsub_real : Set.Ioo (t : ℝ) ((t : ℝ) + 1 / ((m : ℝ) + 1)) ⊆
        (fun r : ℝ≥0 ↦ (r : ℝ)) '' Dᶜ := by
      rintro r ⟨hr1, hr2⟩
      have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr1.le
      refine ⟨Real.toNNReal r, hempty ⟨?_, ?_⟩, Real.coe_toNNReal r hr0⟩
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]
        exact hr1
      · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]
        push_cast
        exact hr2
    have hvol0 : volume (Set.Ioo (t : ℝ) ((t : ℝ) + 1 / ((m : ℝ) + 1))) = 0 :=
      measure_mono_null hsub_real ((hDc.image _).measure_zero volume)
    rw [Real.volume_Ioo] at hvol0
    simp only [add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hvol0
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith
  choose seq hseq using hmem
  refine ⟨seq, fun m ↦ ⟨by simpa [D] using (hseq m).2, (hseq m).1.1.le⟩, ?_⟩
  rw [← NNReal.tendsto_coe]
  have hlim0 : Tendsto (fun m : ℕ ↦ (t : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 ((t : ℝ) + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
    (fun m ↦ NNReal.coe_le_coe.mpr (hseq m).1.1.le)
    (fun m ↦ ?_)
  have hlt := NNReal.coe_lt_coe.mpr (hseq m).1.2
  push_cast at hlt
  exact hlt.le

private lemma tendsto_poissonPartitionCost_right {n : ℕ} (y₀ : MonotoneCadlagHalfLine)
    {s : ℕ → Fin (n + 1) → ℝ≥0} {t : Fin (n + 1) → ℝ≥0}
    (ht : StrictMono t)
    (hs_lim : ∀ i : Fin (n + 1), Tendsto (fun m ↦ s m i) atTop (𝓝 (t i)))
    (hy_lim : ∀ i : Fin (n + 1), Tendsto (fun m ↦ y₀ (s m i)) atTop (𝓝 (y₀ (t i))))
    (hs_mono : ∀ᶠ m in atTop, ∀ k : Fin n, s m k.castSucc < s m k.succ) :
    Tendsto (fun m ↦ poissonPartitionCost y₀ n (s m)) atTop
      (𝓝 (poissonPartitionCost y₀ n t)) := by
  simp_rw [poissonPartitionCost_def]
  have hterm : ∀ k : Fin n, Tendsto
      (fun m ↦ ENNReal.ofReal
        (((s m k.succ : ℝ) - (s m k.castSucc : ℝ)) *
          poissonEntropy ((y₀ (s m k.succ) - y₀ (s m k.castSucc)) /
            ((s m k.succ : ℝ) - (s m k.castSucc : ℝ)))))
      atTop
      (𝓝 (ENNReal.ofReal
        (((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
          poissonEntropy ((y₀ (t k.succ) - y₀ (t k.castSucc)) /
            ((t k.succ : ℝ) - (t k.castSucc : ℝ)))))) := by
    intro k
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hΔ_lim : Tendsto (fun m ↦ (s m k.succ : ℝ) - (s m k.castSucc : ℝ)) atTop
        (𝓝 ((t k.succ : ℝ) - (t k.castSucc : ℝ))) :=
      (NNReal.continuous_coe.continuousAt.tendsto.comp (hs_lim k.succ)).sub
        (NNReal.continuous_coe.continuousAt.tendsto.comp (hs_lim k.castSucc))
    have hΔ_pos : 0 < (t k.succ : ℝ) - (t k.castSucc : ℝ) :=
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht Fin.castSucc_lt_succ))
    have hq_lim : Tendsto (fun m ↦ y₀ (s m k.succ) - y₀ (s m k.castSucc)) atTop
        (𝓝 (y₀ (t k.succ) - y₀ (t k.castSucc))) :=
      (hy_lim k.succ).sub (hy_lim k.castSucc)
    have hratio_lim : Tendsto
        (fun m ↦ (y₀ (s m k.succ) - y₀ (s m k.castSucc)) /
          ((s m k.succ : ℝ) - (s m k.castSucc : ℝ)))
        atTop
        (𝓝 ((y₀ (t k.succ) - y₀ (t k.castSucc)) /
          ((t k.succ : ℝ) - (t k.castSucc : ℝ)))) :=
      hq_lim.div hΔ_lim hΔ_pos.ne'
    have hratio_nn :
        0 ≤ (y₀ (t k.succ) - y₀ (t k.castSucc)) / ((t k.succ : ℝ) - (t k.castSucc : ℝ)) :=
      div_nonneg (sub_nonneg.mpr (y₀.monotone (ht Fin.castSucc_lt_succ).le)) hΔ_pos.le
    have hev_Δ_pos : ∀ᶠ m in atTop, 0 < (s m k.succ : ℝ) - (s m k.castSucc : ℝ) :=
      hΔ_lim.eventually (eventually_gt_nhds hΔ_pos)
    have hent_lim : Tendsto
        (fun m ↦ poissonEntropy
          ((y₀ (s m k.succ) - y₀ (s m k.castSucc)) /
            ((s m k.succ : ℝ) - (s m k.castSucc : ℝ))))
        atTop
        (𝓝 (poissonEntropy
          ((y₀ (t k.succ) - y₀ (t k.castSucc)) /
            ((t k.succ : ℝ) - (t k.castSucc : ℝ))))) := by
      refine (continuousOn_poissonEntropy _ hratio_nn).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hratio_lim ?_
      filter_upwards [hev_Δ_pos, hs_mono] with m hm hs_m
      exact div_nonneg (sub_nonneg.mpr (y₀.monotone (hs_m k).le)) hm.le
    exact hΔ_lim.mul hent_lim
  classical
  have hsum : ∀ F : Finset (Fin n), Tendsto
      (fun m ↦ ∑ k ∈ F, ENNReal.ofReal
        (((s m k.succ : ℝ) - (s m k.castSucc : ℝ)) *
          poissonEntropy ((y₀ (s m k.succ) - y₀ (s m k.castSucc)) /
            ((s m k.succ : ℝ) - (s m k.castSucc : ℝ)))))
      atTop
      (𝓝 (∑ k ∈ F, ENNReal.ofReal
        (((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
          poissonEntropy ((y₀ (t k.succ) - y₀ (t k.castSucc)) /
            ((t k.succ : ℝ) - (t k.castSucc : ℝ)))))) := by
    intro F
    refine Finset.induction_on F ?_ ?_
    · simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    · intro a F' ha ih
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

private lemma exists_continuity_partition_gt (y₀ : MonotoneCadlagHalfLine) {a : ℝ≥0∞}
    (ha : a < poissonRateOne y₀) :
    ∃ (n : ℕ) (s : Fin (n + 1) → ℝ≥0),
      s 0 = 0 ∧ StrictMono s ∧
      (∀ i : Fin (n + 1), i ≠ 0 → ContinuousAt y₀.toSkorokhod (s i)) ∧
      a < poissonPartitionCost y₀ n s := by
  rw [poissonRateOne_eq_iSup_partition] at ha
  obtain ⟨n, ha⟩ := lt_iSup_iff.mp ha
  obtain ⟨t, ha⟩ := lt_iSup_iff.mp ha
  obtain ⟨ht0, ha⟩ := lt_iSup_iff.mp ha
  obtain ⟨ht, hcost_gt⟩ := lt_iSup_iff.mp ha
  have hex_seq : ∀ i : Fin (n + 1), ∃ seq : ℕ → ℝ≥0,
      (∀ m : ℕ, (i = 0 → seq m = 0) ∧
        (i ≠ 0 → ContinuousAt y₀.toSkorokhod (seq m)) ∧ t i ≤ seq m) ∧
      Tendsto seq atTop (𝓝 (t i)) := by
    intro i
    by_cases hi : i = 0
    · refine ⟨fun _ ↦ 0, fun _ ↦ ⟨fun _ ↦ rfl, fun h ↦ absurd hi h, ?_⟩, ?_⟩
      · rw [hi, ht0]
      · rw [hi, ht0]
        exact tendsto_const_nhds
    · obtain ⟨seq, hseq_prop, hseq_lim⟩ := exists_seq_continuousAt_ge y₀.toSkorokhod (t i)
      exact ⟨seq, fun m ↦ ⟨fun h ↦ absurd h hi, fun _ ↦ (hseq_prop m).1, (hseq_prop m).2⟩, hseq_lim⟩
  choose s hs_prop hs_lim using hex_seq
  have hs0 : ∀ m : ℕ, s 0 m = 0 := fun m ↦ (hs_prop 0 m).1 rfl
  have hy_right_lim : ∀ i : Fin (n + 1),
      Tendsto (fun m ↦ y₀ (s i m)) atTop (𝓝 (y₀ (t i))) := by
    intro i
    have hnhds : Tendsto (s i) atTop (𝓝[Set.Ici (t i)] (t i)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hs_lim i)
        (Eventually.of_forall fun m ↦ (hs_prop i m).2.2)
    exact (continuousWithinAt_Ioi_iff_Ici.mp
      (y₀.toSkorokhod.isRightContinuous (t i))).tendsto.comp hnhds
  have hev_step_lt : ∀ᶠ m in atTop, ∀ k : Fin n, s k.castSucc m < s k.succ m := by
    rw [eventually_all]
    intro k
    exact (hs_lim k.castSucc).eventually_lt (hs_lim k.succ) (ht Fin.castSucc_lt_succ)
  let s' : ℕ → Fin (n + 1) → ℝ≥0 := fun m i ↦ s i m
  have hpart_lim : Tendsto (fun m ↦ poissonPartitionCost y₀ n (s' m)) atTop
      (𝓝 (poissonPartitionCost y₀ n t)) :=
    tendsto_poissonPartitionCost_right y₀ ht hs_lim hy_right_lim hev_step_lt
  have hev_gt : ∀ᶠ m in atTop, a < poissonPartitionCost y₀ n (s' m) :=
    hpart_lim.eventually (eventually_gt_nhds hcost_gt)
  obtain ⟨m₀, hm₀_step, hm₀_gt⟩ := (hev_step_lt.and hev_gt).exists
  exact ⟨n, s' m₀, hs0 m₀, Fin.strictMono_iff_lt_succ.mpr hm₀_step,
    fun i hi ↦ (hs_prop i m₀).2.1 hi, hm₀_gt⟩

private lemma continuousAt_eval_of_continuousAt {y₀ : MonotoneCadlagHalfLine} {t : ℝ≥0}
    (ht : ContinuousAt y₀.toSkorokhod t) :
    ContinuousAt (fun y : MonotoneCadlagHalfLine ↦ y t) y₀ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp ht (ε / 2) (half_pos hε)
  let T : ℝ≥0 := t + 1
  let η : ℝ := min (ε / 2) δ
  have hη : 0 < η := lt_min (half_pos hε) hδ
  have hnhds : {x : ProbabilityTheory.SkorokhodSpace ℝ |
      ∃ γ : ProbabilityTheory.SkorokhodSpace.TimeChange,
        ProbabilityTheory.SkorokhodSpace.skorokhodCostAt y₀.toSkorokhod x T γ < η} ∈
      𝓝 y₀.toSkorokhod :=
    ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mpr ⟨T, η, hη, Subset.rfl⟩
  have hev := (MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt
    (x := y₀)).eventually hnhds
  filter_upwards [hev] with y ⟨γ, hγ⟩
  have htT : t ≤ T := le_add_right le_rfl
  have htd : dist (γ t) t < δ := by
    rw [NNReal.dist_eq]
    exact ((ProbabilityTheory.SkorokhodSpace.abs_coe_sub_le_timeDistortion γ htT).trans_lt
      ((ProbabilityTheory.SkorokhodSpace.timeDistortion_le_skorokhodCostAt
        y₀.toSkorokhod y.toSkorokhod T γ).trans_lt hγ)).trans_le (min_le_right _ _)
  have hsup : dist (y₀ (γ t)) (y t) < ε / 2 :=
    ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt
      y₀.toSkorokhod y.toSkorokhod γ htT).trans_lt
      ((ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt
        y₀.toSkorokhod y.toSkorokhod T γ).trans_lt hγ)).trans_le (min_le_left _ _)
  calc dist (y t) (y₀ t)
      ≤ dist (y t) (y₀ (γ t)) + dist (y₀ (γ t)) (y₀ t) := dist_triangle _ _ _
    _ = dist (y₀ (γ t)) (y t) + dist (y₀ (γ t)) (y₀ t) := by rw [dist_comm]
    _ < ε / 2 + ε / 2 := add_lt_add hsup (hball htd)
    _ = ε := add_halves ε

private lemma sum_poissonIncrementRate_eq_poissonPartitionCost (y : MonotoneCadlagHalfLine)
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : StrictMono t) :
    (∑ j : Fin n, poissonIncrementRate (t j.succ - t j.castSucc)
      (y (t j.succ) - y (t j.castSucc))) = poissonPartitionCost y n t := by
  rw [poissonPartitionCost_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hΔ_nn : t j.castSucc < t j.succ := ht Fin.castSucc_lt_succ
  rw [poissonIncrementRate_of_nonneg _ (sub_nonneg.mpr (y.monotone hΔ_nn.le)),
    NNReal.coe_sub hΔ_nn.le]

/-! ### 2. Weak and Full Path-Space LDP for a Single Rescaled Poisson Process -/

private lemma hasWeakLDP_scaledPoissonLawOne_upper :
    ∀ K : Set MonotoneCadlagHalfLine, IsCompact K →
      limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (scaledPoissonLawOne N K)) atTop ≤
        -(↑(sInf (poissonRateOne '' K)) : EReal) := by
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | _
  · have hev : ∀ᶠ N : ℕ in atTop,
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (scaledPoissonLawOne N ∅) = ⊥ :=
      eventually_invSpeedReal_nat_pos.mono fun _ hN ↦ by
        rw [measure_empty, ENNReal.log_zero,
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hN))]
    rw [limsup_congr hev, limsup_const_bot]
    exact bot_le
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  rcases le_or_gt 0 z with hz0 | hzn
  · refine (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun N : ℕ ↦
      mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).coe_nonneg)
        (ENNReal.log_le_zero_iff.mpr (prob_le_one (μ := scaledPoissonLawOne N))))).trans
      (EReal.coe_nonneg.mpr hz0)
  let c : ℝ := -z
  have hc_pos : 0 < c := neg_pos.mpr hzn
  have hz_eq : (z : EReal) = -((ENNReal.ofReal c : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hc_pos.le, ← EReal.coe_neg]
    simp [c]
  rw [hz_eq] at hz
  have hc_lt : ENNReal.ofReal c < sInf (poissonRateOne '' K) :=
    EReal.coe_ennreal_lt_coe_ennreal_iff.mp (EReal.neg_lt_neg_iff.mp hz)
  have hloc : ∀ y₀ ∈ K, ∃ U : Set MonotoneCadlagHalfLine,
      IsOpen U ∧ y₀ ∈ U ∧
      limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (scaledPoissonLawOne N U)) atTop ≤ (z : EReal) := by
    intro y₀ hy₀
    have hy₀_gt : ENNReal.ofReal c < poissonRateOne y₀ :=
      lt_of_lt_of_le hc_lt (sInf_le (mem_image_of_mem _ hy₀))
    obtain ⟨n, s, hs0, hs_mono, hs_cont, hcost_gt⟩ := exists_continuity_partition_gt y₀ hy₀_gt
    let incMap : MonotoneCadlagHalfLine → (Fin n → ℝ) :=
      fun y j ↦ y (s j.succ) - y (s j.castSucc)
    have hinc_meas : Measurable incMap := measurable_pi_iff.mpr fun _ ↦
      (measurable_monotoneCadlagHalfLine_eval _).sub (measurable_monotoneCadlagHalfLine_eval _)
    have hinc_cont : ContinuousAt incMap y₀ := by
      refine continuousAt_pi.mpr fun j ↦ ContinuousAt.sub ?_ ?_
      · exact continuousAt_eval_of_continuousAt (hs_cont j.succ (Fin.succ_ne_zero j))
      · by_cases hj0 : j.castSucc = 0
        · have heq : (fun y : MonotoneCadlagHalfLine ↦ y (s j.castSucc)) = fun _ ↦ 0 := by
            ext y; simp [hj0, hs0]
          rw [heq]
          exact continuousAt_const
        · exact continuousAt_eval_of_continuousAt (hs_cont j.castSucc hj0)
    let J : (Fin n → ℝ) → ℝ≥0∞ := fun v ↦
      ∑ j : Fin n, poissonIncrementRate (s j.succ - s j.castSucc) (v j)
    have hJ_lsc : LowerSemicontinuous J := lowerSemicontinuous_sum fun j _ ↦
      (lowerSemicontinuous_poissonIncrementRate
        (tsub_pos_of_lt (hs_mono Fin.castSucc_lt_succ))).comp (continuous_apply j)
    have hJ_val : J (incMap y₀) = poissonPartitionCost y₀ n s :=
      sum_poissonIncrementRate_eq_poissonPartitionCost y₀ hs_mono
    have hJ_gt : ENNReal.ofReal c < J (incMap y₀) := by rw [hJ_val]; exact hcost_gt
    obtain ⟨r₀, hr₀, hr₀_ball⟩ :=
      Metric.eventually_nhds_iff.mp (hJ_lsc (incMap y₀) (ENNReal.ofReal c) hJ_gt)
    let r : ℝ := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hball_ge : ∀ v ∈ Metric.closedBall (incMap y₀) r, ENNReal.ofReal c ≤ J v := by
      intro v hv
      have hdist : dist v (incMap y₀) < r₀ :=
        (Metric.mem_closedBall.mp hv).trans_lt (half_lt_self hr₀)
      exact (hr₀_ball hdist).le
    obtain ⟨U, hU_sub, hU_open, hy₀_U⟩ :=
      mem_nhds_iff.mp (hinc_cont.preimage_mem_nhds (Metric.ball_mem_nhds (incMap y₀) hr))
    refine ⟨U, hU_open, hy₀_U, ?_⟩
    have hU_closed : U ⊆ incMap ⁻¹' Metric.closedBall (incMap y₀) r :=
      hU_sub.trans (preimage_mono Metric.ball_subset_closedBall)
    have hldp_inc := (hasLDP_scaledPoisson_increments n s hs_mono).upper_bound
      (Metric.closedBall (incMap y₀) r) Metric.isClosed_closedBall
    have hmap_eq : ∀ N : ℕ,
        ((scaledPoissonLawOne N).map incMap) (Metric.closedBall (incMap y₀) r) =
          scaledPoissonLawOne N (incMap ⁻¹' Metric.closedBall (incMap y₀) r) :=
      fun N ↦ Measure.map_apply hinc_meas Metric.isClosed_closedBall.measurableSet
    have hinf_ge : ENNReal.ofReal c ≤ ⨅ v ∈ Metric.closedBall (incMap y₀) r, J v :=
      le_iInf₂ hball_ge
    have hneg_le : -((⨅ v ∈ Metric.closedBall (incMap y₀) r, J v : ℝ≥0∞) : EReal) ≤
        (z : EReal) := by
      rw [hz_eq]
      exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf_ge)
    have hmono_sup :
        limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (scaledPoissonLawOne N U)) atTop ≤
        limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (((scaledPoissonLawOne N).map incMap)
            (Metric.closedBall (incMap y₀) r))) atTop := by
      refine limsup_le_limsup (Eventually.of_forall fun N ↦ ?_)
      rw [hmap_eq N]
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hU_closed))
        (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).coe_nonneg)
    exact hmono_sup.trans (hldp_inc.trans hneg_le)
  classical
  let U : MonotoneCadlagHalfLine → Set MonotoneCadlagHalfLine := fun y₀ ↦
    if h : y₀ ∈ K then (hloc y₀ h).choose else Set.univ
  have hU_nhds : ∀ y₀ ∈ K, U y₀ ∈ 𝓝 y₀ := fun y₀ hy₀ ↦ by
    dsimp only [U]
    split_ifs
    exact (hloc y₀ hy₀).choose_spec.1.mem_nhds (hloc y₀ hy₀).choose_spec.2.1
  obtain ⟨F, hFK, hcov⟩ := hK.elim_nhds_subcover U hU_nhds
  calc limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (scaledPoissonLawOne N K)) atTop
      ≤ limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (scaledPoissonLawOne N (⋃ y₀ ∈ F, U y₀))) atTop := by
        refine limsup_le_limsup (Eventually.of_forall fun N ↦ ?_)
        exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hcov))
          (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).coe_nonneg)
    _ = F.sup (fun y₀ ↦ limsup (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (scaledPoissonLawOne N (U y₀))) atTop) :=
        limsup_mul_log_measure_biUnion_finset tendsto_invSpeedReal_nat_zero
          eventually_invSpeedReal_nat_pos scaledPoissonLawOne F U
    _ ≤ (z : EReal) := by
        refine Finset.sup_le fun y₀ hy₀ ↦ ?_
        have hy₀K : y₀ ∈ K := hFK y₀ hy₀
        dsimp only [U]
        split_ifs
        exact (hloc y₀ hy₀K).choose_spec.2.2

private lemma hasWeakLDP_scaledPoissonLawOne_lower :
    ∀ G : Set MonotoneCadlagHalfLine, IsOpen G →
      -(↑(sInf (poissonRateOne '' G)) : EReal) ≤
        liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (scaledPoissonLawOne N G)) atTop := by
  intro G hG
  rw [EReal.neg_le]
  refine EReal.le_of_forall_lt_iff_le.mp fun r hr ↦ ?_
  have hr_pos : 0 < r :=
    EReal.coe_pos.mp ((EReal.coe_ennreal_nonneg _).trans_lt hr)
  have hr_eq : (r : EReal) = (ENNReal.ofReal r : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hr_pos.le]
  rw [hr_eq] at hr
  have hsInf_lt : sInf (poissonRateOne '' G) < ENNReal.ofReal r :=
    EReal.coe_ennreal_lt_coe_ennreal_iff.mp hr
  obtain ⟨_, ⟨y, hyG, rfl⟩, hy_lt⟩ := sInf_lt_iff.mp hsInf_lt
  have hy_ne_top : poissonRateOne y ≠ ⊤ := ne_top_of_lt hy_lt
  have hpoint : -((poissonRateOne y : ℝ≥0∞) : EReal) ≤
      liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
        ENNReal.log (scaledPoissonLawOne N G)) atTop := by
    by_cases hy_top : poissonRateOne y = ⊤
    · exact absurd hy_top hy_ne_top
    have hex_deriv : ∃ ydot : ℝ → ℝ, HasLocallyIntegrableDeriv y ydot := by
      by_contra hnone
      apply hy_top
      rw [poissonRateOne_def, iInf_eq_top]
      intro ydot
      rw [iInf_eq_top]
      intro hydot
      exact (hnone ⟨ydot, hydot⟩).elim
    obtain ⟨ydot, hydot⟩ := hex_deriv
    have hy_cont : Continuous (fun t : ℝ≥0 ↦ y t) := by
      have hint : ∀ a b : ℝ, IntervalIntegrable ydot volume a b := fun a b ↦
        (hydot.2.1.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      have hprim : Continuous (fun r : ℝ ↦ y 0 + ∫ s in (0 : ℝ)..r, ydot s) :=
        continuous_const.add (intervalIntegral.continuous_primitive hint 0)
      have heq : (fun t : ℝ≥0 ↦ y t) = fun t : ℝ≥0 ↦ y 0 + ∫ s in (0 : ℝ)..(t : ℝ), ydot s :=
        funext hydot.2.2
      rw [heq]
      exact hprim.comp NNReal.continuous_coe
    obtain ⟨G', hG'_open, hG'_pre⟩ := isOpen_induced_iff.mp hG
    have hyG' : y.toSkorokhod ∈ G' := by
      rw [← Set.mem_preimage, hG'_pre]
      exact hyG
    obtain ⟨T₀, ε, hε, hball_G'⟩ :=
      ProbabilityTheory.SkorokhodSpace.mem_nhds_iff.mp (hG'_open.mem_nhds hyG')
    let T : ℝ≥0 := max T₀ 1
    have hT₀_le : T₀ ≤ T := le_max_left _ _
    have hT_pos : (0 : ℝ) < (T : ℝ) :=
      lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_right T₀ 1)
    have hy_uc : UniformContinuousOn (fun t : ℝ≥0 ↦ y t) (Set.Icc (0 : ℝ≥0) T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hy_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hy_uc
    obtain ⟨δ, hδ, hδ_uc⟩ := hy_uc (ε / 4) (by linarith)
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((T : ℝ) / δ)
    let n : ℕ := n₀ + 1
    have hn_pos : 0 < n := Nat.succ_pos n₀
    have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hstep_lt_δ : (T : ℝ) / (n : ℝ) < δ := by
      have h1 : (T : ℝ) / δ < (n : ℝ) := hn₀.trans (by exact_mod_cast Nat.lt_succ_self n₀)
      have h2 : (T : ℝ) < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
      exact (div_lt_iff₀ hn_real).mpr (by linarith)
    let t : Fin (n + 1) → ℝ≥0 := fun i ↦ ⟨(i : ℝ) / (n : ℝ) * (T : ℝ), by positivity⟩
    have ht_coe : ∀ i : Fin (n + 1), (t i : ℝ) = (i : ℝ) / (n : ℝ) * (T : ℝ) := fun _ ↦ rfl
    have ht0 : t 0 = 0 := by ext; simp [ht_coe]
    have ht_last : t (Fin.last n) = T := by
      ext
      rw [ht_coe, Fin.val_last, div_self hn_real.ne', one_mul]
    have ht_mono : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
      rw [← NNReal.coe_lt_coe, ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]
      push_cast
      have hlt : (j : ℝ) < (j : ℝ) + 1 := lt_add_one _
      have hdiv : (j : ℝ) / (n : ℝ) < ((j : ℝ) + 1) / (n : ℝ) :=
        div_lt_div_of_pos_right hlt hn_real
      exact mul_lt_mul_of_pos_right hdiv hT_pos
    have hy_step : ∀ j : Fin n, y (t j.succ) - y (t j.castSucc) < ε / 4 := fun j ↦ by
      have hj1 : t j.castSucc ∈ Set.Icc (0 : ℝ≥0) T :=
        ⟨zero_le, ht_last ▸ ht_mono.monotone (Fin.le_last _)⟩
      have hj2 : t j.succ ∈ Set.Icc (0 : ℝ≥0) T :=
        ⟨zero_le, ht_last ▸ ht_mono.monotone (Fin.le_last _)⟩
      have hdist_t : dist (t j.succ) (t j.castSucc) < δ := by
        rw [NNReal.dist_eq, ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]
        have hdiff : ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) * (T : ℝ) - (j : ℝ) / (n : ℝ) * (T : ℝ) =
            (T : ℝ) / (n : ℝ) := by
          push_cast; ring
        rw [hdiff, abs_of_pos (div_pos hT_pos hn_real)]
        exact hstep_lt_δ
      have hdy := hδ_uc (t j.succ) hj2 (t j.castSucc) hj1 hdist_t
      rw [Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (y.monotone (ht_mono Fin.castSucc_lt_succ).le))] at hdy
      exact hdy
    let incMap : MonotoneCadlagHalfLine → (Fin n → ℝ) :=
      fun z j ↦ z (t j.succ) - z (t j.castSucc)
    have hinc_meas : Measurable incMap := measurable_pi_iff.mpr fun _ ↦
      (measurable_monotoneCadlagHalfLine_eval _).sub (measurable_monotoneCadlagHalfLine_eval _)
    let η : ℝ := ε / (4 * (n : ℝ))
    have hη : 0 < η := by dsimp only [η]; positivity
    let U : Set (Fin n → ℝ) := {v : Fin n → ℝ | ∀ j : Fin n, |v j - incMap y j| < η}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ j : Fin n, (fun v : Fin n → ℝ ↦ v j) ⁻¹' Metric.ball (incMap y j) η := by
        ext v
        simp only [U, mem_ofPred_eq, mem_iInter, mem_preimage, Metric.mem_ball, Real.dist_eq]
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦ (Metric.isOpen_ball).preimage (continuous_apply j)
    have hy_mem_U : incMap y ∈ U := fun j ↦ by simpa [sub_self, abs_zero] using hη
    have hpre_sub : incMap ⁻¹' U ⊆ G := by
      intro z hzU
      have hgrid_err : ∀ (k : ℕ) (hk : k ≤ n),
          |z (t ⟨k, Nat.lt_succ_of_le hk⟩) - y (t ⟨k, Nat.lt_succ_of_le hk⟩)| ≤ (k : ℝ) * η := by
        intro k
        induction k with
        | zero =>
          intro _
          have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 := rfl
          simp [h0, ht0, MonotoneCadlagHalfLine.map_zero]
        | succ k ih =>
          intro hk1
          have hk : k ≤ n := Nat.le_of_lt hk1
          have ihk := ih hk
          let j : Fin n := ⟨k, hk1⟩
          have hjk : j.castSucc = ⟨k, Nat.lt_succ_of_le hk⟩ := rfl
          have hjs : j.succ = ⟨k + 1, Nat.lt_succ_of_le hk1⟩ := rfl
          have hinc_err : |(z (t j.succ) - z (t j.castSucc)) -
              (y (t j.succ) - y (t j.castSucc))| < η := hzU j
          have hsplit : z (t j.succ) - y (t j.succ) =
              (z (t j.castSucc) - y (t j.castSucc)) +
                ((z (t j.succ) - z (t j.castSucc)) - (y (t j.succ) - y (t j.castSucc))) := by
            ring
          rw [← hjs]
          rw [← hjk] at ihk
          calc |z (t j.succ) - y (t j.succ)|
              ≤ |z (t j.castSucc) - y (t j.castSucc)| +
                  |(z (t j.succ) - z (t j.castSucc)) - (y (t j.succ) - y (t j.castSucc))| := by
                rw [hsplit]; exact abs_add_le _ _
            _ ≤ (k : ℝ) * η + η := add_le_add ihk hinc_err.le
            _ = ((k + 1 : ℕ) : ℝ) * η := by push_cast; ring
      have hgrid_quarter : ∀ i : Fin (n + 1), |z (t i) - y (t i)| ≤ ε / 4 := fun i ↦ by
        have hi : i.1 ≤ n := Nat.le_of_lt_succ i.2
        have h1 := hgrid_err i.1 hi
        have hi_coe : ((i.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
        have h2 : (i.1 : ℝ) * η ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_right hi_coe hη.le
        have h3 : (n : ℝ) * η = ε / 4 := by dsimp only [η]; field_simp [hn_real.ne']
        exact h1.trans (h2.trans_eq h3)
      have hunif_T : ∀ s : ℝ≥0, s ≤ T → |z s - y s| ≤ ε / 2 := fun s hsT ↦ by
        rcases eq_or_lt_of_le hsT with rfl | hs_lt
        · rw [← ht_last]
          exact (hgrid_quarter (Fin.last n)).trans (by linarith)
        · let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ t i ≤ s
          have h0S : (0 : Fin (n + 1)) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ht0]; exact zero_le⟩
          let kmax : Fin (n + 1) := S.max' ⟨0, h0S⟩
          have hkmax_le : t kmax ≤ s := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0S⟩)).2
          have hkmax_ne : kmax ≠ Fin.last n := by
            intro heq
            rw [heq, ht_last] at hkmax_le
            exact not_lt_of_ge hkmax_le hs_lt
          let j : Fin n := kmax.castPred hkmax_ne
          have hj_cast : t j.castSucc ≤ s := by simpa [j] using hkmax_le
          have hs_lt_succ : s < t j.succ := by
            by_contra hnot
            push Not at hnot
            have hmem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            have hle := Finset.le_max' S j.succ hmem
            have hlt : kmax < j.succ := by
              rw [← Fin.castSucc_castPred kmax hkmax_ne]
              exact Fin.castSucc_lt_succ
            exact not_lt_of_ge hle hlt
          have hz_lo : z (t j.castSucc) ≤ z s := z.monotone hj_cast
          have hz_hi : z s ≤ z (t j.succ) := z.monotone hs_lt_succ.le
          have hy_lo : y (t j.castSucc) ≤ y s := y.monotone hj_cast
          have hy_hi : y s ≤ y (t j.succ) := y.monotone hs_lt_succ.le
          have hstep_y : y (t j.succ) - y (t j.castSucc) ≤ ε / 4 := (hy_step j).le
          have herr_lo : |z (t j.castSucc) - y (t j.castSucc)| ≤ ε / 4 := hgrid_quarter j.castSucc
          have herr_hi : |z (t j.succ) - y (t j.succ)| ≤ ε / 4 := hgrid_quarter j.succ
          rw [abs_le] at herr_lo herr_hi ⊢
          exact ⟨by linarith, by linarith⟩
      rw [← hG'_pre, Set.mem_preimage]
      refine hball_G' ⟨OrderIso.refl ℝ≥0, max_lt (by simpa using hε) ?_⟩
      have hsup_le : ProbabilityTheory.SkorokhodSpace.distSupAt
          y.toSkorokhod z.toSkorokhod (OrderIso.refl ℝ≥0) T₀ ≤ ε / 2 := by
        refine ciSup_le fun s ↦ ?_
        rw [OrderIso.refl_apply, dist_comm, Real.dist_eq]
        exact hunif_T s.1 (s.2.trans hT₀_le)
      exact hsup_le.trans_lt (half_lt_self hε)
    have hldp_inc := (hasLDP_scaledPoisson_increments n t ht_mono).lower_bound U hU_open
    let J : (Fin n → ℝ) → ℝ≥0∞ := fun v ↦
      ∑ j : Fin n, poissonIncrementRate (t j.succ - t j.castSucc) (v j)
    have hrate_le :
        -((poissonRateOne y : ℝ≥0∞) : EReal) ≤ -((⨅ v ∈ U, J v : ℝ≥0∞) : EReal) := by
      refine EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
      calc (⨅ v ∈ U, J v)
          ≤ J (incMap y) := iInf₂_le (incMap y) hy_mem_U
        _ = poissonPartitionCost y n t :=
            sum_poissonIncrementRate_eq_poissonPartitionCost y ht_mono
        _ ≤ poissonRateOne y := poissonPartitionCost_le_poissonRateOne y ht_mono
    have hmap_le : ∀ N : ℕ,
        ((scaledPoissonLawOne N).map incMap) U ≤ scaledPoissonLawOne N G := fun N ↦ by
      rw [Measure.map_apply hinc_meas hU_open.measurableSet]
      exact measure_mono hpre_sub
    have hlim_le :
        liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (((scaledPoissonLawOne N).map incMap) U)) atTop ≤
        liminf (fun N : ℕ ↦ ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (scaledPoissonLawOne N G)) atTop := by
      refine liminf_le_liminf (Eventually.of_forall fun N ↦ ?_)
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hmap_le N))
        (EReal.coe_nonneg.mpr (invSpeedReal (N : ℝ)).coe_nonneg)
    exact hrate_le.trans (hldp_inc.trans hlim_le)
  rw [EReal.neg_le] at hpoint
  refine hpoint.trans (le_of_lt ?_)
  rw [hr_eq]
  exact EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hy_lt

/-- **Weak path-space LDP for a single rescaled unit-rate Poisson process** on
$\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)$ at speed $N^{-1}$ with rate `poissonRateOne`. -/
theorem hasWeakLDP_scaledPoissonLawOne :
    HasWeakLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) scaledPoissonLawOne poissonRateOne where
  lowerSemicontinuous := lowerSemicontinuous_poissonRateOne
  lower_bound := hasWeakLDP_scaledPoissonLawOne_lower
  upper_bound := hasWeakLDP_scaledPoissonLawOne_upper

/-- **Full path-space LDP for a single rescaled unit-rate Poisson process** on
$\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)$ at speed $N^{-1}$ with rate `poissonRateOne`. -/
theorem hasLDP_scaledPoissonLawOne :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) scaledPoissonLawOne poissonRateOne :=
  hasWeakLDP_scaledPoissonLawOne.hasLDP_of_isExponentiallyTight
    tendsto_invSpeedReal_nat_zero isExponentiallyTight_scaledPoissonLawOne

/-! ### 3. $M$-Channel Product Tensorization and Path-Space Sanov Theorem -/

/-- **Full $M$-channel path-space LDP** for $M$ independent rescaled unit-rate Poisson processes on
$\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$ at speed $N^{-1}$ with rate `poissonRate`. -/
theorem hasLDP_scaledPoissonLaw (M : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (scaledPoissonLaw M) poissonRate := by
  induction M with
  | zero =>
    have : Subsingleton (Fin 0 → MonotoneCadlagHalfLine) :=
      ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
    have hrate0 : (poissonRate (M := 0)) = fun _ ↦ 0 := by
      ext y
      rw [poissonRate_eq_sum_poissonRateOne]
      simp
    rw [hrate0]
    refine ⟨lowerSemicontinuous_const, fun G _ ↦ ?_, fun F _ ↦ ?_⟩
    · rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      · have hGuniv : G = Set.univ := Set.eq_univ_of_forall fun x ↦
          (Subsingleton.elim x x₀).symm ▸ hx₀
        subst hGuniv
        simp
    · rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · have hev : ∀ᶠ N : ℕ in atTop,
            ((invSpeedReal (N : ℝ) : ℝ) : EReal) * ENNReal.log (scaledPoissonLaw 0 N ∅) = ⊥ :=
          eventually_invSpeedReal_nat_pos.mono fun _ hN ↦ by
            rw [measure_empty, ENNReal.log_zero,
              EReal.mul_bot_of_pos (EReal.coe_pos.mpr (NNReal.coe_pos.mpr hN))]
        rw [limsup_congr hev, limsup_const_bot]
        exact bot_le
      · have hFuniv : F = Set.univ := Set.eq_univ_of_forall fun x ↦
          (Subsingleton.elim x x₀).symm ▸ hx₀
        subst hFuniv
        simp
  | succ m ih =>
    have : RegularSpace MonotoneCadlagHalfLine :=
      MonotoneCadlagHalfLine.isInducing_toSkorokhod.regularSpace
    let e : MonotoneCadlagHalfLine × (Fin m → MonotoneCadlagHalfLine) ≃ₜ
        (Fin (m + 1) → MonotoneCadlagHalfLine) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun y ↦ (y 0, fun i : Fin m ↦ y i.succ)
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun y ↦ Fin.cons_self_tail y
        continuous_toFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
        continuous_invFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ) }
    have hprod := product_ldp_sumRate tendsto_invSpeedReal_nat_zero
      hasLDP_scaledPoissonLawOne ih isExponentiallyTight_scaledPoissonLawOne
      (isExponentiallyTight_scaledPoissonLaw m)
    have hcontr := hprod.1.map hprod.2 e.continuous
    have hrate_eq : TauCeti.Probability.contractedRate e
        (sumRate poissonRateOne (poissonRate (M := m))) =
        poissonRate (M := m + 1) := by
      ext y
      rw [TauCeti.Probability.contractedRate_apply]
      have hpre : e ⁻¹' {y} = {e.symm y} := by
        ext p
        simp only [mem_preimage, mem_singleton_iff]
        exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
      rw [hpre, iInf_singleton, sumRate_apply,
        poissonRate_eq_sum_poissonRateOne, poissonRate_eq_sum_poissonRateOne, Fin.sum_univ_succ]
      rfl
    have hlaw_eq : (fun N : ℕ ↦ ((scaledPoissonLawOne N).prod (scaledPoissonLaw m N)).map e) =
        scaledPoissonLaw (m + 1) := by
      funext N
      let eΩ : PoissonOmega (m + 1) ≃ᵐ PoissonChannelOmega × PoissonOmega m :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ PoissonChannelOmega) 0
      have hmp : MeasurePreserving eΩ (poissonProductMeasure (m + 1))
          (poissonChannelMeasure.prod (poissonProductMeasure m)) := by
        rw [poissonProductMeasure_def, poissonProductMeasure_def]
        exact MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ poissonChannelMeasure) 0
      have he_app : ∀ p : MonotoneCadlagHalfLine × (Fin m → MonotoneCadlagHalfLine),
          e p = Fin.cons p.1 p.2 := fun _ ↦ rfl
      have hcomp : (e ∘ Prod.map (scaledPoissonPathOne N) (scaledPoissonPath m N)) =
          scaledPoissonPath (m + 1) N ∘ eΩ.symm := by
        funext ⟨ω₀, ω'⟩
        have heq_symm : eΩ.symm (ω₀, ω') = Fin.cons ω₀ ω' :=
          MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons ω₀ ω'
        funext α
        rw [Function.comp_apply, Function.comp_apply, Prod.map_apply, he_app, heq_symm]
        refine Fin.cases ?_ ?_ α
        · simp [scaledPoissonPath_apply]
        · intro j
          simp [scaledPoissonPath_apply]
      rw [scaledPoissonLawOne_def, scaledPoissonLaw_def, scaledPoissonLaw_def,
        Measure.map_prod_map poissonChannelMeasure (poissonProductMeasure m)
          (measurable_scaledPoissonPathOne N) (measurable_scaledPoissonPath m N),
        Measure.map_map e.continuous.measurable
          ((measurable_scaledPoissonPathOne N).prodMap (measurable_scaledPoissonPath m N)),
        hcomp,
        ← Measure.map_map (measurable_scaledPoissonPath (m + 1) N) eΩ.symm.measurable,
        hmp.symm.map_eq]
    rw [hrate_eq, hlaw_eq] at hcontr
    exact hcontr

/-- **Path-space Sanov theorem**: for every $M \in \mathbb{N}$, the joint law `scaledPoissonLaw M N`
of $M$ independent rescaled unit-rate Poisson processes on
$\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$ satisfies the full large deviation principle at
speed $N^{-1}$ with the good rate function `poissonRate`. -/
theorem theorem_sanov (M : ℕ) :
    HasLDP atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ)) (scaledPoissonLaw M) poissonRate ∧
      IsGoodRateFunction (poissonRate (M := M)) :=
  ⟨hasLDP_scaledPoissonLaw M, isGoodRateFunction_poissonRate⟩

end Papers.arxiv_2406_12493
