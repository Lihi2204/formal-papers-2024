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

public import Papers.arxiv_2406_12493.PoissonRateDuality
public import Papers.arxiv_2406_12493.TrajectoryTopology
public import TauCeti.Probability.LargeDeviations.Basic

import PaperLib.Probability.SkorokhodSpace.HalfLineCompactness
import Papers.arxiv_2406_12493.PoissonLdpAux

/-!
# Poisson Rate Goodness and Reaction-Cost Lower Semicontinuity

Lower semicontinuity and good-rate compactness for the scaled Poisson process rate functional
$\mathcal{I}$ in Section 4 of Barbet, MacLaurin, and Silverstein (`arXiv:2406.12493v1`), together
with the Legendre variational representation and joint lower semicontinuity of the extended-real
reaction cost `reactionCostENN`:

1. **Lower semicontinuity and goodness (`lowerSemicontinuous_poissonRateOne`,
   `lowerSemicontinuous_poissonRate`, `isGoodRateFunction_poissonRateOne`,
   `isGoodRateFunction_poissonRate`)**:
   - Lower semicontinuity in the Skorokhod $J_1$ topology from right-approximation at continuity
     points, and compact sublevel sets via Billingsley's half-line compactness criterion.
2. **Reaction-cost Legendre representation and lower semicontinuity
   (`reactionCostENN_eq_iSup_legendre`, `lowerSemicontinuous_reactionCostENN`)**:
   - Variational identity
     $L_\lambda(q) = \sup_{\theta \in \mathbb{R}} (\theta q - \lambda(e^\theta - 1))$
     for $\lambda \ge 0$ and joint lower semicontinuity on $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `lowerSemicontinuous_poissonRateOne`, `lowerSemicontinuous_poissonRate`,
  `isGoodRateFunction_poissonRateOne`, `isGoodRateFunction_poissonRate`
- `reactionCostENN_eq_iSup_legendre`, `lowerSemicontinuous_reactionCostENN`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`):
  - Section 4 (lower semicontinuity and compact level sets of the Poisson rate functional
    $\mathcal{I}$) and Section 1.1 (reaction cost $L_\lambda(q)$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Lower Semicontinuity and Goodness of $\mathcal{I}_1$ and $\mathcal{I}$ -/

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

private lemma tendsto_poissonPartitionCost_of_tendsto {n : ℕ}
    {s : ℕ → Fin (n + 1) → ℝ≥0} {t : Fin (n + 1) → ℝ≥0}
    {v : ℕ → Fin (n + 1) → ℝ} {w : Fin (n + 1) → ℝ}
    (ht : StrictMono t) (hs_lim : ∀ i : Fin (n + 1), Tendsto (fun m ↦ s m i) atTop (𝓝 (t i)))
    (hv_lim : ∀ i : Fin (n + 1), Tendsto (fun m ↦ v m i) atTop (𝓝 (w i)))
    (hv_ev_mono : ∀ᶠ m in atTop, ∀ k : Fin n, v m k.castSucc ≤ v m k.succ)
    (hw_mono : ∀ k : Fin n, w k.castSucc ≤ w k.succ) :
    Tendsto
      (fun m ↦ ∑ k : Fin n, ENNReal.ofReal
        (((s m k.succ : ℝ) - (s m k.castSucc : ℝ)) *
          poissonEntropy ((v m k.succ - v m k.castSucc) /
            ((s m k.succ : ℝ) - (s m k.castSucc : ℝ)))))
      atTop
      (𝓝 (∑ k : Fin n, ENNReal.ofReal
        (((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
          poissonEntropy ((w k.succ - w k.castSucc) /
            ((t k.succ : ℝ) - (t k.castSucc : ℝ)))))) := by
  have hterm : ∀ k : Fin n, Tendsto
      (fun m ↦ ENNReal.ofReal
        (((s m k.succ : ℝ) - (s m k.castSucc : ℝ)) *
          poissonEntropy ((v m k.succ - v m k.castSucc) /
            ((s m k.succ : ℝ) - (s m k.castSucc : ℝ)))))
      atTop
      (𝓝 (ENNReal.ofReal
        (((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
          poissonEntropy ((w k.succ - w k.castSucc) /
            ((t k.succ : ℝ) - (t k.castSucc : ℝ)))))) := by
    intro k
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hΔ_lim : Tendsto (fun m ↦ (s m k.succ : ℝ) - (s m k.castSucc : ℝ)) atTop
        (𝓝 ((t k.succ : ℝ) - (t k.castSucc : ℝ))) :=
      (NNReal.continuous_coe.continuousAt.tendsto.comp (hs_lim k.succ)).sub
        (NNReal.continuous_coe.continuousAt.tendsto.comp (hs_lim k.castSucc))
    have hΔ_pos : 0 < (t k.succ : ℝ) - (t k.castSucc : ℝ) :=
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht Fin.castSucc_lt_succ))
    have hq_lim : Tendsto (fun m ↦ v m k.succ - v m k.castSucc) atTop
        (𝓝 (w k.succ - w k.castSucc)) :=
      (hv_lim k.succ).sub (hv_lim k.castSucc)
    have hratio_lim : Tendsto
        (fun m ↦ (v m k.succ - v m k.castSucc) / ((s m k.succ : ℝ) - (s m k.castSucc : ℝ)))
        atTop
        (𝓝 ((w k.succ - w k.castSucc) / ((t k.succ : ℝ) - (t k.castSucc : ℝ)))) :=
      hq_lim.div hΔ_lim hΔ_pos.ne'
    have hratio_w_nn : 0 ≤ (w k.succ - w k.castSucc) / ((t k.succ : ℝ) - (t k.castSucc : ℝ)) :=
      div_nonneg (sub_nonneg.mpr (hw_mono k)) hΔ_pos.le
    have hev_Δ_pos : ∀ᶠ m in atTop, 0 < (s m k.succ : ℝ) - (s m k.castSucc : ℝ) :=
      hΔ_lim.eventually (eventually_gt_nhds hΔ_pos)
    have hent_lim : Tendsto
        (fun m ↦ poissonEntropy
          ((v m k.succ - v m k.castSucc) / ((s m k.succ : ℝ) - (s m k.castSucc : ℝ))))
        atTop
        (𝓝 (poissonEntropy
          ((w k.succ - w k.castSucc) / ((t k.succ : ℝ) - (t k.castSucc : ℝ))))) := by
      refine (continuousOn_poissonEntropy _ hratio_w_nn).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hratio_lim ?_
      filter_upwards [hev_Δ_pos, hv_ev_mono] with m hm hv_m
      exact div_nonneg (sub_nonneg.mpr (hv_m k)) hm.le
    exact hΔ_lim.mul hent_lim
  classical
  have hsum : ∀ F : Finset (Fin n), Tendsto
      (fun m ↦ ∑ k ∈ F, ENNReal.ofReal
        (((s m k.succ : ℝ) - (s m k.castSucc : ℝ)) *
          poissonEntropy ((v m k.succ - v m k.castSucc) /
            ((s m k.succ : ℝ) - (s m k.castSucc : ℝ)))))
      atTop
      (𝓝 (∑ k ∈ F, ENNReal.ofReal
        (((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
          poissonEntropy ((w k.succ - w k.castSucc) /
            ((t k.succ : ℝ) - (t k.castSucc : ℝ)))))) := by
    intro F
    refine Finset.induction_on F ?_ ?_
    · simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    · intro a F' ha ih
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

private lemma isOpen_poissonPartitionCost_gt_at {n : ℕ} (y₀ : MonotoneCadlagHalfLine)
    {s₀ : Fin (n + 1) → ℝ≥0} (hs₀_0 : s₀ 0 = 0) (hs₀_mono : StrictMono s₀)
    (hs₀_cont : ∀ i : Fin (n + 1), i ≠ 0 → ContinuousAt y₀.toSkorokhod (s₀ i))
    {c : ℝ≥0∞} (hgt : c < poissonPartitionCost y₀ n s₀) :
    {y : MonotoneCadlagHalfLine | c < poissonPartitionCost y n s₀} ∈ 𝓝 y₀ := by
  by_contra hnot
  have hnot_ev : ¬ ∀ᶠ y in 𝓝 y₀, c < poissonPartitionCost y n s₀ := hnot
  have hfreq : ∃ᶠ y in 𝓝 y₀, poissonPartitionCost y n s₀ ≤ c := by
    intro hev
    exact hnot_ev (hev.mono fun y hy ↦ lt_of_not_ge hy)
  have hmem : y₀ ∈ closure {y : MonotoneCadlagHalfLine | poissonPartitionCost y n s₀ ≤ c} :=
    mem_closure_iff_frequently.mpr hfreq
  obtain ⟨yk, hyk_le, hyk_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  have hsk_lim : Tendsto (fun k ↦ (yk k).toSkorokhod) atTop (𝓝 y₀.toSkorokhod) :=
    MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp hyk_lim
  have heval_lim : ∀ i : Fin (n + 1), Tendsto (fun k ↦ yk k (s₀ i)) atTop (𝓝 (y₀ (s₀ i))) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp [hs₀_0, MonotoneCadlagHalfLine.map_zero]
    · exact tendsto_apply_of_tendsto_skorokhod hsk_lim (hs₀_cont i hi)
  have hcost_lim : Tendsto (fun k ↦ poissonPartitionCost (yk k) n s₀) atTop
      (𝓝 (poissonPartitionCost y₀ n s₀)) := by
    simp_rw [poissonPartitionCost_def]
    exact tendsto_poissonPartitionCost_of_tendsto
      (s := fun _ ↦ s₀) (t := s₀) (v := fun k i ↦ yk k (s₀ i)) (w := fun i ↦ y₀ (s₀ i))
      hs₀_mono (fun _ ↦ tendsto_const_nhds) heval_lim
      (Eventually.of_forall fun k _ ↦ (yk k).monotone (hs₀_mono Fin.castSucc_lt_succ).le)
      (fun _ ↦ y₀.monotone (hs₀_mono Fin.castSucc_lt_succ).le)
  have hle : poissonPartitionCost y₀ n s₀ ≤ c := le_of_tendsto' hcost_lim hyk_le
  exact not_lt_of_ge hle hgt

/-- **Lower semicontinuity of $\mathcal{I}_1$**: the single-channel Poisson rate functional is
lower semicontinuous on $\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)$ equipped with the
Skorokhod $J_1$ topology. -/
theorem lowerSemicontinuous_poissonRateOne : LowerSemicontinuous poissonRateOne := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro c
  rw [isOpen_iff_mem_nhds]
  intro y₀ hy₀
  simp only [Set.mem_preimage, Set.mem_Ioi] at hy₀
  rw [poissonRateOne_eq_iSup_partition] at hy₀
  obtain ⟨n, hy₀⟩ := lt_iSup_iff.mp hy₀
  obtain ⟨t, hy₀⟩ := lt_iSup_iff.mp hy₀
  obtain ⟨ht0, hy₀⟩ := lt_iSup_iff.mp hy₀
  obtain ⟨ht, hcost_gt⟩ := lt_iSup_iff.mp hy₀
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
      (𝓝 (poissonPartitionCost y₀ n t)) := by
    simp_rw [poissonPartitionCost_def]
    exact tendsto_poissonPartitionCost_of_tendsto
      (s := s') (t := t) (v := fun m i ↦ y₀ (s' m i)) (w := fun i ↦ y₀ (t i))
      ht hs_lim hy_right_lim
      (hev_step_lt.mono fun m hm k ↦ y₀.monotone (hm k).le)
      (fun _ ↦ y₀.monotone (ht Fin.castSucc_lt_succ).le)
  have hev_gt : ∀ᶠ m in atTop, c < poissonPartitionCost y₀ n (s' m) :=
    hpart_lim.eventually (eventually_gt_nhds hcost_gt)
  obtain ⟨m₀, hm₀_step, hm₀_gt⟩ := (hev_step_lt.and hev_gt).exists
  let s₀ : Fin (n + 1) → ℝ≥0 := s' m₀
  have hs₀_0 : s₀ 0 = 0 := hs0 m₀
  have hs₀_mono : StrictMono s₀ := Fin.strictMono_iff_lt_succ.mpr hm₀_step
  have hnhds_gt : {y : MonotoneCadlagHalfLine | c < poissonPartitionCost y n s₀} ∈ 𝓝 y₀ :=
    isOpen_poissonPartitionCost_gt_at y₀ hs₀_0 hs₀_mono (fun i hi ↦ (hs_prop i m₀).2.1 hi) hm₀_gt
  refine Filter.mem_of_superset hnhds_gt fun y hy ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi] at hy ⊢
  exact hy.trans_le (poissonPartitionCost_le_poissonRateOne y hs₀_mono)

/-- **Lower semicontinuity of $\mathcal{I}$**: the $M$-channel Poisson rate functional is lower
semicontinuous on $\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$. -/
theorem lowerSemicontinuous_poissonRate {M : ℕ} : LowerSemicontinuous (poissonRate (M := M)) := by
  induction M with
  | zero =>
    have heq : (poissonRate (M := 0)) = fun _ ↦ 0 := by
      ext y
      rw [poissonRate_eq_sum_poissonRateOne]
      simp
    rw [heq]
    exact lowerSemicontinuous_const
  | succ m ih =>
    have heq : (poissonRate (M := m + 1)) =
        (sumRate poissonRateOne (poissonRate (M := m))) ∘
          fun y : Fin (m + 1) → MonotoneCadlagHalfLine ↦ (y 0, fun i : Fin m ↦ y i.succ) := by
      ext y
      rw [Function.comp_apply, sumRate_apply,
        poissonRate_eq_sum_poissonRateOne, poissonRate_eq_sum_poissonRateOne, Fin.sum_univ_succ]
    rw [heq]
    refine (lowerSemicontinuous_sumRate
      lowerSemicontinuous_poissonRateOne ih).comp ?_
    exact (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)

private lemma sublevel_poissonRateOne_increment_bound {y : MonotoneCadlagHalfLine} {C : ℝ}
    (hC : 0 ≤ C) (hy : poissonRateOne y ≤ ENNReal.ofReal C) {s u : ℝ≥0} (hsu : s < u)
    {B : ℝ} (hB : 0 < B) :
    Real.log B * (y u - y s) - B * ((u : ℝ) - (s : ℝ)) ≤ C := by
  have hΔ : 0 < (u : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hsu)
  have hq : 0 ≤ y u - y s := sub_nonneg.mpr (y.monotone hsu.le)
  have hpart_le : ENNReal.ofReal (((u : ℝ) - (s : ℝ)) *
      poissonEntropy ((y u - y s) / ((u : ℝ) - (s : ℝ)))) ≤ ENNReal.ofReal C := by
    by_cases hs0 : s = 0
    · subst hs0
      let t : Fin 2 → ℝ≥0 := ![0, u]
      have ht : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i; exact hsu
      have hc := (poissonPartitionCost_le_poissonRateOne y ht).trans hy
      simpa [poissonPartitionCost_def, t] using hc
    · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs0
      let t : Fin 3 → ℝ≥0 := ![0, s, u]
      have ht : StrictMono t := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i
        · exact hs_pos
        · exact hsu
      have hc := (poissonPartitionCost_le_poissonRateOne y ht).trans hy
      have hterm1 : ENNReal.ofReal (((u : ℝ) - (s : ℝ)) *
          poissonEntropy ((y u - y s) / ((u : ℝ) - (s : ℝ)))) ≤ poissonPartitionCost y 2 t := by
        rw [poissonPartitionCost_def, Fin.sum_univ_two]
        exact le_add_of_nonneg_left zero_le
      exact hterm1.trans hc
  have hreal : ((u : ℝ) - (s : ℝ)) *
      poissonEntropy ((y u - y s) / ((u : ℝ) - (s : ℝ))) ≤ C :=
    (ENNReal.ofReal_le_ofReal_iff hC).mp hpart_le
  exact (mul_linear_le_mul_poissonEntropy hB hΔ hq).trans hreal

private lemma isCompact_closure_image_sublevel {α : ℝ≥0∞} (hα : α ≠ ∞) :
    IsCompact (closure (MonotoneCadlagHalfLine.toSkorokhod ''
      {y : MonotoneCadlagHalfLine | poissonRateOne y ≤ α})) := by
  let C : ℝ := α.toReal
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hα_eq : ENNReal.ofReal C = α := ENNReal.ofReal_toReal hα
  rw [ProbabilityTheory.SkorokhodSpace.isCompact_closure_iff_supNormAt_and_stepModulusAt]
  refine ⟨fun T ↦ ?_, fun T ε hε ↦ ?_⟩
  · refine ⟨C + Real.exp 1 * ((T : ℝ) + 1), ?_⟩
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change poissonRateOne y ≤ α at hy
    rw [← hα_eq] at hy
    refine ProbabilityTheory.SkorokhodSpace.supNormAt_le fun t ht ↦ ?_
    have hT1 : (0 : ℝ≥0) < T + 1 := by positivity
    have hinc := sublevel_poissonRateOne_increment_bound hC hy hT1 (Real.exp_pos 1)
    simp only [Real.log_exp, one_mul, y.map_zero, sub_zero, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_zero] at hinc
    have hyt : 0 ≤ y t := y.nonneg t
    have hyT1 : y t ≤ y (T + 1) := y.monotone (ht.trans (le_add_right le_rfl))
    change |y t| ≤ C + Real.exp 1 * ((T : ℝ) + 1)
    rw [abs_of_nonneg hyt]
    linarith
  · let B : ℝ := Real.exp (4 * (C + 1) / ε)
    have hB : 0 < B := Real.exp_pos _
    have hlogB : Real.log B = 4 * (C + 1) / ε := Real.log_exp _
    have hlogB_pos : 0 < Real.log B := by rw [hlogB]; positivity
    let δ : ℝ := min 1 (1 / (2 * B))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    refine ⟨δ, hδ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change poissonRateOne y ≤ α at hy
    rw [← hα_eq] at hy
    let hstep : ℝ := 3 * δ / 2
    have hh_pos : 0 < hstep := by dsimp only [hstep]; positivity
    let k : ℕ := ⌊(T : ℝ) / hstep⌋₊
    let t : Fin (k + 2) → ℝ≥0 := fun j ↦
      ⟨(j : ℝ) * hstep, mul_nonneg (Nat.cast_nonneg j) hh_pos.le⟩
    have ht_coe : ∀ j : Fin (k + 2), (t j : ℝ) = (j : ℝ) * hstep := fun _ ↦ rfl
    have ht0 : t 0 = 0 := by ext; rw [ht_coe]; simp
    have htT : T < t (Fin.last (k + 1)) := by
      rw [← NNReal.coe_lt_coe, ht_coe, Fin.val_last, ← div_lt_iff₀ hh_pos]
      exact_mod_cast Nat.lt_floor_add_one ((T : ℝ) / hstep)
    have hgap : ∀ j : Fin (k + 1), δ < (t j.succ : ℝ) - (t j.castSucc : ℝ) := by
      intro j
      rw [ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]
      dsimp only [hstep]
      push_cast
      linarith
    have hosc : ∀ (j : Fin (k + 1)) (u v : ℝ≥0),
        t j.castSucc ≤ u → u < t j.succ → t j.castSucc ≤ v → v < t j.succ →
        |y.toSkorokhod u - y.toSkorokhod v| ≤ ε / 2 := by
      intro j u v hu1 hu2 hv1 hv2
      have hdiff_grid : (t j.succ : ℝ) - (t j.castSucc : ℝ) = hstep := by
        rw [ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]
        push_cast
        ring
      have hinc_grid : y (t j.succ) - y (t j.castSucc) ≤ ε / 2 := by
        have hinc := sublevel_poissonRateOne_increment_bound hC hy
          (Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by
            rw [← NNReal.coe_lt_coe, ht_coe, ht_coe, Fin.val_succ, Fin.val_castSucc]
            push_cast
            linarith) (Fin.castSucc_lt_succ (i := j))) hB
        rw [hdiff_grid] at hinc
        have hBδ : B * δ ≤ 1 / 2 := by
          have h := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (2 * B))) hB.le
          have h1 : B * (1 / (2 * B)) = 1 / 2 := by field_simp [hB.ne']
          linarith
        have hB_step : B * hstep ≤ 1 := by
          dsimp only [hstep]
          linarith
        have hmul_le : Real.log B * (y (t j.succ) - y (t j.castSucc)) ≤ C + 1 := by linarith
        have hdiv := (le_div_iff₀' hlogB_pos).mpr hmul_le
        have hrhs : (C + 1) / Real.log B = ε / 4 := by
          rw [hlogB]
          field_simp [hε.ne', (show 0 < C + 1 by linarith).ne']
        linarith
      have h0_le : y (t j.castSucc) ≤ y u := y.monotone hu1
      have h1_le : y u ≤ y (t j.succ) := y.monotone hu2.le
      have h2_le : y (t j.castSucc) ≤ y v := y.monotone hv1
      have h3_le : y v ≤ y (t j.succ) := y.monotone hv2.le
      change |y u - y v| ≤ ε / 2
      rw [abs_le]
      constructor <;> linarith
    exact (ProbabilityTheory.SkorokhodSpace.stepModulusAt_le_of_partition (half_pos hε).le
      ht0 htT hgap hosc).trans_lt (half_lt_self hε)

private lemma isClosed_image_sublevel (α : ℝ≥0∞) :
    IsClosed (MonotoneCadlagHalfLine.toSkorokhod ''
      {y : MonotoneCadlagHalfLine | poissonRateOne y ≤ α}) := by
  refine IsSeqClosed.isClosed fun x x₀ hx hx_lim ↦ ?_
  choose y hy_mem hy_eq using hx
  have hx₀_mono : Monotone x₀ := by
    intro s u hsu
    obtain ⟨seq_s, hs_prop, hs_lim⟩ := exists_seq_continuousAt_ge x₀ s
    obtain ⟨seq_u, hu_prop, hu_lim⟩ := exists_seq_continuousAt_ge x₀ u
    let b : ℕ → ℝ≥0 := fun m ↦ max (seq_s m) (seq_u m)
    have hb_cont : ∀ m : ℕ, ContinuousAt x₀ (b m) := fun m ↦ by
      dsimp only [b]
      rcases le_total (seq_s m) (seq_u m) with hle | hge
      · rw [max_eq_right hle]; exact (hu_prop m).1
      · rw [max_eq_left hge]; exact (hs_prop m).1
    have hb_lim : Tendsto b atTop (𝓝 u) := by
      have heq : max s u = u := max_eq_right hsu
      rw [← heq]
      exact hs_lim.max hu_lim
    have hb_ge : ∀ m : ℕ, u ≤ b m := fun m ↦ (hu_prop m).2.trans (le_max_right _ _)
    have hstep_le : ∀ m : ℕ, x₀ (seq_s m) ≤ x₀ (b m) := by
      intro m
      have h1 : Tendsto (fun n ↦ y n (seq_s m)) atTop (𝓝 (x₀ (seq_s m))) :=
        (tendsto_apply_of_tendsto_skorokhod hx_lim (hs_prop m).1).congr fun n ↦ by
          rw [← hy_eq n]; rfl
      have h2 : Tendsto (fun n ↦ y n (b m)) atTop (𝓝 (x₀ (b m))) :=
        (tendsto_apply_of_tendsto_skorokhod hx_lim (hb_cont m)).congr fun n ↦ by
          rw [← hy_eq n]; rfl
      exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦ (y n).monotone (le_max_left _ _)
    have hnhds_s : Tendsto seq_s atTop (𝓝[Set.Ici s] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
        (Eventually.of_forall fun m ↦ (hs_prop m).2)
    have hnhds_b : Tendsto b atTop (𝓝[Set.Ici u] u) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
        (Eventually.of_forall hb_ge)
    have hlim_s : Tendsto (fun m ↦ x₀ (seq_s m)) atTop (𝓝 (x₀ s)) :=
      (continuousWithinAt_Ioi_iff_Ici.mp (x₀.isRightContinuous s)).tendsto.comp hnhds_s
    have hlim_b : Tendsto (fun m ↦ x₀ (b m)) atTop (𝓝 (x₀ u)) :=
      (continuousWithinAt_Ioi_iff_Ici.mp (x₀.isRightContinuous u)).tendsto.comp hnhds_b
    exact le_of_tendsto_of_tendsto' hlim_s hlim_b hstep_le
  have hx₀_zero : x₀ 0 = 0 := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have hev := (ProbabilityTheory.SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hx_lim)
      0 ε hε
    obtain ⟨n, γ, hγ⟩ := hev.exists
    have hγ0 : γ 0 = 0 := OrderIso.map_bot γ
    have hxn0 : x n 0 = 0 := by
      rw [← hy_eq n]
      exact (y n).map_zero
    have hd := ((ProbabilityTheory.SkorokhodSpace.dist_le_distSupAt x₀ (x n) γ
      (show (0 : ℝ≥0) ∈ Set.Iic (0 : ℝ≥0) from le_rfl)).trans
      (ProbabilityTheory.SkorokhodSpace.distSupAt_le_skorokhodCostAt
      x₀ (x n) 0 γ)).trans_lt hγ
    rw [hγ0, hxn0] at hd
    exact hd.le
  let y₀ : MonotoneCadlagHalfLine := ⟨x₀, hx₀_zero, hx₀_mono⟩
  have hy₀_lim : Tendsto y atTop (𝓝 y₀) := by
    rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.tendsto_nhds_iff]
    exact hx_lim.congr fun n ↦ (hy_eq n).symm
  have hclosed_level : IsClosed {y : MonotoneCadlagHalfLine | poissonRateOne y ≤ α} :=
    lowerSemicontinuous_poissonRateOne.isClosed_preimage α
  exact ⟨y₀, hclosed_level.isSeqClosed hy_mem hy₀_lim, rfl⟩

/-- **Goodness of $\mathcal{I}_1$**: the single-channel Poisson rate functional is lower
semicontinuous and has compact sublevel sets $\{\mathcal{I}_1 \le \alpha\}$ for every
$\alpha < \infty$. -/
theorem isGoodRateFunction_poissonRateOne :
    TauCeti.Probability.IsGoodRateFunction poissonRateOne where
  lowerSemicontinuous := lowerSemicontinuous_poissonRateOne
  isCompact_sublevel α hα := by
    let K : Set MonotoneCadlagHalfLine := {y | poissonRateOne y ≤ α}
    let A : Set (ProbabilityTheory.SkorokhodSpace ℝ) :=
      MonotoneCadlagHalfLine.toSkorokhod '' K
    have hA_cpt : IsCompact A := by
      have hcl := isCompact_closure_image_sublevel hα
      rwa [(isClosed_image_sublevel α).closure_eq] at hcl
    have hemb : Topology.IsEmbedding MonotoneCadlagHalfLine.toSkorokhod :=
      ⟨MonotoneCadlagHalfLine.isInducing_toSkorokhod,
        MonotoneCadlagHalfLine.toSkorokhod_injective⟩
    rw [hemb.isCompact_iff]
    exact hA_cpt

/-- **Goodness of $\mathcal{I}$**: the $M$-channel Poisson rate functional is a good rate
function on $\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M$. -/
theorem isGoodRateFunction_poissonRate {M : ℕ} :
    TauCeti.Probability.IsGoodRateFunction (poissonRate (M := M)) := by
  induction M with
  | zero =>
    have : Subsingleton (Fin 0 → MonotoneCadlagHalfLine) :=
      ⟨fun a b ↦ funext fun i ↦ Fin.elim0 i⟩
    exact TauCeti.Probability.isGoodRateFunction_of_lowerSemicontinuous
      lowerSemicontinuous_poissonRate
  | succ m ih =>
    let e : (Fin (m + 1) → MonotoneCadlagHalfLine) ≃ₜ
        MonotoneCadlagHalfLine × (Fin m → MonotoneCadlagHalfLine) :=
      { toFun := fun y ↦ (y 0, fun i : Fin m ↦ y i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun y ↦ Fin.cons_self_tail y
        right_inv := fun p ↦ by ext <;> simp
        continuous_toFun :=
          (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦ Fin.cases continuous_fst
          (fun j ↦ (continuous_apply j).comp continuous_snd) i }
    have heq : (poissonRate (M := m + 1)) =
        (sumRate poissonRateOne (poissonRate (M := m))) ∘ e := by
      ext y
      rw [Function.comp_apply, sumRate_apply,
        poissonRate_eq_sum_poissonRateOne, poissonRate_eq_sum_poissonRateOne, Fin.sum_univ_succ]
      rfl
    have hsum := isGoodRateFunction_sumRate
      isGoodRateFunction_poissonRateOne ih
    refine ⟨lowerSemicontinuous_poissonRate, fun α hα ↦ ?_⟩
    rw [heq]
    exact (e.isCompact_preimage).mpr (hsum.isCompact_sublevel α hα)

/-! ### 2. Legendre Variational Representation and Lower Semicontinuity of `reactionCostENN` -/

private lemma reactionCostENN_eq (lam q : ℝ) :
    reactionCostENN lam q =
      if q < 0 then ⊤
      else if lam ≤ 0 then (if q = 0 then 0 else ⊤)
      else ENNReal.ofReal (reactionCost lam q) :=
  rfl

/-- For every $\lambda \ge 0$ and $q \in \mathbb{R}$, the extended-real reaction cost admits the
Legendre–Fenchel representation
$$L_\lambda(q) = \sup_{\theta \in \mathbb{R}} (\theta q - \lambda (e^\theta - 1))_+$$
in $\mathbb{R}_{\ge 0} \cup \{\infty\}$. -/
theorem reactionCostENN_eq_iSup_legendre {lam : ℝ} (hlam : 0 ≤ lam) (q : ℝ) :
    reactionCostENN lam q = ⨆ θ : ℝ, ENNReal.ofReal (θ * q - lam * (Real.exp θ - 1)) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [zero_mul, sub_zero]
    by_cases hq : q = 0
    · subst hq
      rw [reactionCostENN_eq]
      simp
    · rw [reactionCostENN_zero_of_ne_zero hq]
      symm
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      refine le_iSup_of_le ((r : ℝ) / q) ?_
      rw [div_mul_cancel₀ _ hq, ENNReal.ofReal_coe_nnreal]
  · rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
    · have hlhs : reactionCostENN lam q = ⊤ := by
        rw [reactionCostENN_eq]
        simp [hq_neg]
      rw [hlhs]
      symm
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      let θ : ℝ := (r : ℝ) / q
      have hθ_nonpos : θ ≤ 0 := div_nonpos_of_nonneg_of_nonpos r.coe_nonneg hq_neg.le
      have hexp_le : Real.exp θ ≤ 1 := Real.exp_le_one_iff.mpr hθ_nonpos
      have hmul_nonpos : lam * (Real.exp θ - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (sub_nonpos.mpr hexp_le)
      refine le_iSup_of_le θ ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hθq : θ * q = (r : ℝ) := div_mul_cancel₀ _ hq_neg.ne
      linarith
    · rw [reactionCostENN_of_pos_of_nonneg hlam_pos le_rfl, reactionCost_of_pos hlam_pos,
        zero_div, poissonEntropy_zero, mul_one]
      refine le_antisymm ?_ ?_
      · have hlim : Tendsto
            (fun n : ℕ ↦ ENNReal.ofReal ((-(n : ℝ)) * 0 - lam * (Real.exp (-(n : ℝ)) - 1)))
            atTop (𝓝 (ENNReal.ofReal lam)) := by
          refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
          have hexp0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
          have hsub : Tendsto (fun n : ℕ ↦ 0 - lam * (Real.exp (-(n : ℝ)) - 1))
              atTop (𝓝 (0 - lam * (0 - 1))) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.mul (hexp0.sub tendsto_const_nhds))
          simpa using hsub
        exact le_of_tendsto' hlim fun n ↦ le_iSup_of_le (-(n : ℝ)) le_rfl
      · refine iSup_le fun θ ↦ ENNReal.ofReal_le_ofReal ?_
        have hexp_pos : 0 < lam * Real.exp θ := mul_pos hlam_pos (Real.exp_pos θ)
        linarith
    · rw [reactionCostENN_of_pos_of_nonneg hlam_pos hq_pos.le, reactionCost_of_pos hlam_pos,
        poissonEntropy_of_pos (div_pos hq_pos hlam_pos)]
      refine le_antisymm ?_ ?_
      · refine le_iSup_of_le (Real.log (q / lam)) ?_
        rw [Real.exp_log (div_pos hq_pos hlam_pos)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        field_simp [hlam_pos.ne']
        ring
      · refine iSup_le fun θ ↦ ENNReal.ofReal_le_ofReal ?_
        let u : ℝ := θ - Real.log (q / lam)
        have hθ_eq : θ = Real.log (q / lam) + u := by dsimp only [u]; ring
        have hexp_eq : Real.exp θ = (q / lam) * Real.exp u := by
          rw [hθ_eq, Real.exp_add, Real.exp_log (div_pos hq_pos hlam_pos)]
        have hu : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
        have hqu : q * (u + 1) ≤ q * Real.exp u := mul_le_mul_of_nonneg_left hu hq_pos.le
        have hlam_exp : lam * Real.exp θ = q * Real.exp u := by
          rw [hexp_eq]
          field_simp [hlam_pos.ne']
        have hrhs : lam * (q / lam * Real.log (q / lam) - q / lam + 1) =
            q * Real.log (q / lam) - q + lam := by
          field_simp [hlam_pos.ne']
        rw [hrhs, mul_sub, hlam_exp, hθ_eq]
        linarith

/-- Joint lower semicontinuity of $(\lambda, q) \mapsto L_\lambda(q)$ on $\mathbb{R} \times
\mathbb{R}$ (and in particular on $[0, \infty) \times \mathbb{R}$). -/
theorem lowerSemicontinuous_reactionCostENN :
    LowerSemicontinuous (fun p : ℝ × ℝ ↦ reactionCostENN p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ reactionCostENN p.1 p.2) =
      fun p ↦ ⨆ θ : ℝ, ENNReal.ofReal (θ * p.2 - max p.1 0 * (Real.exp θ - 1)) := by
    ext ⟨lam, q⟩
    have hmax : reactionCostENN lam q = reactionCostENN (max lam 0) q := by
      rw [reactionCostENN_eq, reactionCostENN_eq]
      by_cases hq : q < 0
      · simp [hq]
      · by_cases hlam : lam ≤ 0
        · simp [hq, hlam]
        · push Not at hlam
          simp [hq, not_le.mpr hlam, max_eq_left hlam.le]
    rw [hmax, reactionCostENN_eq_iSup_legendre (le_max_right lam 0) q]
  rw [heq]
  refine lowerSemicontinuous_iSup fun θ ↦ ?_
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (θ * p.2 - max p.1 0 * (Real.exp θ - 1))) :=
    ENNReal.continuous_ofReal.comp
      ((continuous_const.mul continuous_snd).sub
        ((continuous_fst.max continuous_const).mul continuous_const))
  exact hcont.lowerSemicontinuous

end Papers.arxiv_2406_12493

