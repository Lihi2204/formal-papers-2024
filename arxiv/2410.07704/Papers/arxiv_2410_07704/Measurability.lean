module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sucker, Peter Ochs, "A
   Generalization Result for Convergence in Learning-to-Optimize", arXiv:2410.07704 (v1),
   https://arxiv.org/abs/2410.07704v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07704.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Measurability of Parametric Trajectory Events and Subdifferential Selection

Measurability results for the parametric optimization trajectory events and partial limiting
subdifferential correspondence from Section 7.1 and Appendices C–F of Michael Sucker and
Peter Ochs, *"A Generalization Result for Convergence in Learning-to-Optimize"*
(`arXiv:2410.07704v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_07704.lem_stationary_points_closed`: closedness of `setCrit ℓ`.
* `Papers.arxiv_2410_07704.lem_convergent_sequences_are_measurable_of_isClosed`,
  `Papers.arxiv_2410_07704.lem_convergent_sequences_are_measurable`: measurability of
  `setConvOf crit` over Polish Borel spaces and of `setConv ℓ` under `IsNonsmoothLoss ℓ`.
* `Papers.arxiv_2410_07704.lem_measurability_suff_desc_cond`: measurability of `setDesc ℓ`.
* `Papers.arxiv_2410_07704.lem_closed_valued_and_measurable`: closed-valuedness, Effros
  measurability, and measurable effective domain of `partialSubdiff ℓ`.
* `Papers.arxiv_2410_07704.cor_existence_measurable_selection`,
  `Papers.arxiv_2410_07704.measurable_extendSubdiffSel`: existence of a measurable selection
  on `SetValuedMap.dom (partialSubdiff ℓ)` and measurability of `extendSubdiffSel`.
* `Papers.arxiv_2410_07704.lem_measurability_relative_error_condition`: measurability of
  `setErr ℓ v`.
* `Papers.arxiv_2410_07704.measurableSet_setBoundTilde`,
  `Papers.arxiv_2410_07704.lem_bounded_sequences_are_measurable`: measurability of
  `setBoundTilde` and `setBound`.
* `Papers.arxiv_2410_07704.IsNonsmoothLoss.measurable_loss`,
  `Papers.arxiv_2410_07704.measurableSet_setGood`: Borel measurability of a lower
  semicontinuous loss and measurability of `setGood ℓ v`.

## Source correspondence

* `sections/theory.tex`:
  - Lemma `\ref{lemma:convergent_sequences_are_measurable}`:
    `lem_convergent_sequences_are_measurable`.
  - Lemma `\ref{lemma:measurability_suff_desc_cond}`: `lem_measurability_suff_desc_cond`.
  - Lemma `\ref{lemma:measurability_relative_error_condition}`:
    `lem_measurability_relative_error_condition`.
  - Lemma `\ref{lemma:bounded_sequences_are_measurable}`: `lem_bounded_sequences_are_measurable`.
* `sections/appendix.tex`:
  - Lemma `\ref{Lem:stationary_points_closed}`: `lem_stationary_points_closed`.
  - Appendix C proof: `lem_convergent_sequences_are_measurable_of_isClosed`.
  - Lemma 14.2: `lem_closed_valued_and_measurable`,
    `isMeasurableSetValued_partialSubdiff`.
  - Corollary 14.3:
    `cor_existence_measurable_selection`, `cor_existence_measurable_selection_global`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07704

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Closedness of Stationary Points and Measurability of Convergent Sequences -/

section ConvergentEvents

/-- Closedness of stationary points (`Lemma 12.1`,
`sections/appendix.tex:L96-98`): if `ℓ` satisfies `IsNonsmoothLoss ℓ`, then its parametric
critical-point set `setCrit ℓ` is closed in `EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin d)`.
-/
theorem lem_stationary_points_closed {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ) :
    IsClosed (setCrit ℓ) := by
  have hosc : Dynamics.IsOuterSemicontinuousOn (partialSubdiff ℓ) Set.univ :=
    (isNonsmoothLoss_iff.mp hℓ).2.2.2
  refine IsSeqClosed.isClosed fun ps ⟨p, z⟩ hmem hlim ↦ ?_
  rw [mem_setCrit_iff]
  have hwithin : Dynamics.IsOuterSemicontinuousWithinAt (partialSubdiff ℓ) Set.univ (z, p) :=
    (Dynamics.isOuterSemicontinuousOn_iff.mp hosc) (z, p) (Set.mem_univ _)
  have hmem' : ∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin d)) ∈ partialSubdiff ℓ ((ps n).2, (ps n).1) :=
    fun n ↦ by
      have hn := hmem n
      rw [setCrit_def] at hn
      exact hn
  exact (Dynamics.isOuterSemicontinuousWithinAt_iff.mp hwithin)
    (xs := fun n ↦ ((ps n).2, (ps n).1)) (ys := fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)))
    (fun _ ↦ Set.mem_univ _)
    ((continuous_snd.prodMk continuous_fst).continuousAt.tendsto.comp hlim)
    hmem'
    tendsto_const_nhds

/-- General Polish-space measurability of `setConvOf crit`: whenever `P` and `Z` are Polish
Borel spaces and `crit : Set (P × Z)` is closed, the set of parameter-trajectory pairs `(p, ξ)`
such that `ξ` converges to some `zStar` with `(p, zStar) ∈ crit` is measurable in
`P × (ℕ → Z)`. -/
theorem lem_convergent_sequences_are_measurable_of_isClosed {P Z : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {crit : Set (P × Z)} (hcrit : IsClosed crit) :
    MeasurableSet (setConvOf crit) := by
  by_cases hne : crit = ∅
  · have hempty : setConvOf crit = ∅ := by
      ext ⟨p, ξ⟩
      simp [hne, mem_setConvOf_iff]
    rw [hempty]
    exact MeasurableSet.empty
  · obtain ⟨⟨p₀, z₀⟩, _⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have : Nonempty P := ⟨p₀⟩
    have : Nonempty Z := ⟨z₀⟩
    have : Nonempty (P × Z) := ⟨(p₀, z₀)⟩
    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable P
    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Z
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (P × Z)
    let r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by positivity
    have hr_lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    let B : ℕ → ℕ → Set (P × Z) := fun m k ↦ Metric.ball (d m) (r k)
    let ultBall : ℕ → ℕ → Set (P × (ℕ → Z)) :=
      fun m k ↦ ⋃ N : ℕ, ⋂ t ≥ N, {pξ | (pξ.1, pξ.2 t) ∈ B m k}
    let C : Set (P × (ℕ → Z)) :=
      ⋂ k : ℕ, ⋃ m ∈ {m : ℕ | (crit ∩ B m k).Nonempty}, ultBall m k
    have hC_meas : MeasurableSet C := by
      refine MeasurableSet.iInter fun k ↦ MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ ?_
      refine MeasurableSet.iUnion fun N ↦ MeasurableSet.biInter (Set.to_countable _) fun t _ ↦ ?_
      have hmap : Measurable (fun pξ : P × (ℕ → Z) ↦ (pξ.1, pξ.2 t)) :=
        measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)
      exact (Metric.isOpen_ball.measurableSet).preimage hmap
    have h_eq : setConvOf crit = C := by
      ext ⟨p, ξ⟩
      constructor
      · intro hpξ
        obtain ⟨zStar, hz_crit, hz_lim⟩ := mem_setConvOf_iff.mp hpξ
        refine Set.mem_iInter.mpr fun k ↦ ?_
        obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hd (p, zStar) (r k / 2) (half_pos (hr_pos k))
        have hdm : dist (p, zStar) (d m) < r k / 2 := by
          simpa [dist_comm] using hm
        have h_inter : (crit ∩ B m k).Nonempty := by
          refine ⟨(p, zStar), hz_crit, Metric.mem_ball.mpr ?_⟩
          linarith [hr_pos k]
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_lim (r k / 2) (half_pos (hr_pos k))
        refine Set.mem_iUnion₂.mpr ⟨m, h_inter, Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr ?_⟩⟩
        intro t ht
        have hp_dist : dist p (d m).1 < r k := by
          have hp_le : dist p (d m).1 ≤ dist (p, zStar) (d m) := by
            rw [Prod.dist_eq]
            exact le_max_left _ _
          linarith [hr_pos k]
        have hz_dist : dist zStar (d m).2 < r k / 2 := by
          have hz_le : dist zStar (d m).2 ≤ dist (p, zStar) (d m) := by
            rw [Prod.dist_eq]
            exact le_max_right _ _
          exact hz_le.trans_lt hdm
        have hξ_dist : dist (ξ t) (d m).2 < r k := by
          calc dist (ξ t) (d m).2 ≤ dist (ξ t) zStar + dist zStar (d m).2 := dist_triangle _ _ _
            _ < r k / 2 + r k / 2 := add_lt_add (hN t ht) hz_dist
            _ = r k := add_halves (r k)
        exact Metric.mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt hp_dist hξ_dist)
      · intro hC
        have hstep : ∀ k : ℕ, ∃ m : ℕ, (crit ∩ B m k).Nonempty ∧
            ∃ N : ℕ, ∀ t ≥ N, (p, ξ t) ∈ B m k := fun k ↦ by
          obtain ⟨m, hm_inter, hm_ult⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hC k)
          obtain ⟨N, hN⟩ := Set.mem_iUnion.mp hm_ult
          exact ⟨m, hm_inter, N, fun t ht ↦ Set.mem_iInter₂.mp hN t ht⟩
        choose m hm_inter N hN using hstep
        choose c hc using hm_inter
        let x : ℕ → P × Z := fun k ↦ d (m k)
        have hx_cauchy : CauchySeq x := by
          rw [Metric.cauchySeq_iff]
          intro ε hε
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hr_lim (ε / 2) (half_pos hε)
          refine ⟨K, fun k hk l hl ↦ ?_⟩
          let T := max (N k) (N l)
          have hTk : dist (p, ξ T) (x k) < r k := Metric.mem_ball.mp (hN k T (le_max_left _ _))
          have hTl : dist (p, ξ T) (x l) < r l := Metric.mem_ball.mp (hN l T (le_max_right _ _))
          have hrk : r k < ε / 2 := by
            simpa [Real.dist_eq, abs_of_pos (hr_pos k)] using hK k hk
          have hrl : r l < ε / 2 := by
            simpa [Real.dist_eq, abs_of_pos (hr_pos l)] using hK l hl
          calc dist (x k) (x l) ≤ dist (x k) (p, ξ T) + dist (p, ξ T) (x l) :=
                dist_triangle _ _ _
            _ = dist (p, ξ T) (x k) + dist (p, ξ T) (x l) := by rw [dist_comm (x k)]
            _ < r k + r l := add_lt_add hTk hTl
            _ < ε / 2 + ε / 2 := add_lt_add hrk hrl
            _ = ε := add_halves ε
        obtain ⟨⟨pStar, zStar⟩, hx_lim⟩ := cauchySeq_tendsto_of_complete hx_cauchy
        have hp_tend : Tendsto (fun k ↦ (x k).1) atTop (𝓝 p) := by
          refine tendsto_iff_dist_tendsto_zero.mpr ?_
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hr_lim
          have hNk : dist (p, ξ (N k)) (x k) < r k := Metric.mem_ball.mp (hN k (N k) le_rfl)
          have h1 : dist (x k).1 p ≤ dist (p, ξ (N k)) (x k) := by
            rw [dist_comm (x k).1 p, Prod.dist_eq]
            exact le_max_left _ _
          exact h1.trans hNk.le
        have hp_eq : pStar = p :=
          tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hx_lim) hp_tend
        rw [hp_eq] at hx_lim
        have hc_lim : Tendsto c atTop (𝓝 (p, zStar)) := by
          refine tendsto_iff_dist_tendsto_zero.mpr ?_
          have hbound_lim : Tendsto (fun k ↦ r k + dist (x k) (p, zStar)) atTop (𝓝 (0 + 0)) :=
            hr_lim.add (tendsto_iff_dist_tendsto_zero.mp hx_lim)
          rw [add_zero] at hbound_lim
          refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hbound_lim
          have hck : dist (c k) (x k) < r k := Metric.mem_ball.mp (hc k).2
          exact (dist_triangle (c k) (x k) (p, zStar)).trans (add_le_add hck.le le_rfl)
        have hz_crit : (p, zStar) ∈ crit :=
          hcrit.mem_of_tendsto hc_lim (Eventually.of_forall fun k ↦ (hc k).1)
        have hξ_lim : Tendsto ξ atTop (𝓝 zStar) := by
          refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
          obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hr_lim (ε / 2) (half_pos hε)
          obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hx_lim (ε / 2) (half_pos hε)
          let k := max K₁ K₂
          refine ⟨N k, fun t ht ↦ ?_⟩
          have ht_ball : dist (p, ξ t) (x k) < r k := Metric.mem_ball.mp (hN k t ht)
          have h_rk : r k < ε / 2 := by
            simpa [Real.dist_eq, abs_of_pos (hr_pos k)] using hK₁ k (le_max_left _ _)
          have h_xk : dist (x k) (p, zStar) < ε / 2 := hK₂ k (le_max_right _ _)
          have h1 : dist (ξ t) (x k).2 ≤ dist (p, ξ t) (x k) := by
            rw [Prod.dist_eq]
            exact le_max_right _ _
          have h2 : dist (x k).2 zStar ≤ dist (x k) (p, zStar) := by
            rw [Prod.dist_eq]
            exact le_max_right _ _
          calc dist (ξ t) zStar ≤ dist (ξ t) (x k).2 + dist (x k).2 zStar :=
                dist_triangle _ _ _
            _ ≤ dist (p, ξ t) (x k) + dist (x k) (p, zStar) := add_le_add h1 h2
            _ < r k + ε / 2 := add_lt_add ht_ball h_xk
            _ < ε / 2 + ε / 2 := by linarith
            _ = ε := add_halves ε
        exact mem_setConvOf_iff.mpr ⟨zStar, hz_crit, hξ_lim⟩
    rw [h_eq]
    exact hC_meas

/-- Measurability of the parametric convergent-sequence event `setConv ℓ` under
`IsNonsmoothLoss ℓ` (`Lemma 7.1`,
`sections/theory.tex:L12-19`). -/
theorem lem_convergent_sequences_are_measurable {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ) :
    MeasurableSet (setConv ℓ) := by
  rw [setConv_def]
  exact lem_convergent_sequences_are_measurable_of_isClosed (lem_stationary_points_closed hℓ)

end ConvergentEvents

/-! ### 2. Measurability of Sufficient-Descent, Relative-Error, and Bounded Events -/

section ConditionEvents

/-- Measurability of the parametric sufficient-descent event `setDesc ℓ` (`Lemma 7.2`,
`sections/theory.tex:L25-33`). -/
theorem lem_measurability_suff_desc_cond {Z P : Type*}
    [NormedAddCommGroup Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace P] {ℓ : Z × P → ℝ≥0∞} (hℓ : Measurable ℓ) :
    MeasurableSet (setDesc ℓ) := by
  let finSet : ℕ → Set (P × (ℕ → Z)) :=
    fun t ↦ {pξ | ℓ (pξ.2 t, pξ.1) ≠ ⊤}
  let descSet : {a : ℚ // 0 < a} → ℕ → Set (P × (ℕ → Z)) :=
    fun a t ↦ {pξ | (ℓ (pξ.2 (t + 1), pξ.1)).toReal +
      (a.1 : ℝ) * ‖pξ.2 (t + 1) - pξ.2 t‖ ^ 2 ≤ (ℓ (pξ.2 t, pξ.1)).toReal}
  have h_eq : setDesc ℓ =
      (⋂ t : ℕ, finSet t) ∩ (⋃ a : {a : ℚ // 0 < a}, ⋂ t : ℕ, descSet a t) := by
    ext ⟨p, ξ⟩
    simp only [mem_setDesc_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, finSet, descSet]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨a, ha_pos, ha_desc⟩
      obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn ha_pos
      have hq_rat : 0 < q := Rat.cast_pos.mp hq_pos
      refine ⟨⟨q, hq_rat⟩, fun t ↦ ?_⟩
      have hmul : (q : ℝ) * ‖ξ (t + 1) - ξ t‖ ^ 2 ≤ a * ‖ξ (t + 1) - ξ t‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hq_lt.le (sq_nonneg _)
      linarith [ha_desc t]
    · rintro ⟨⟨q, hq⟩, hq_desc⟩
      exact ⟨(q : ℝ), Rat.cast_pos.mpr hq, hq_desc⟩
  rw [h_eq]
  refine (MeasurableSet.iInter fun t ↦ ?_).inter
    (MeasurableSet.iUnion fun a ↦ MeasurableSet.iInter fun t ↦ ?_)
  · have hmap : Measurable (fun pξ : P × (ℕ → Z) ↦ ℓ (pξ.2 t, pξ.1)) :=
      hℓ.comp (((measurable_pi_apply t).comp measurable_snd).prodMk measurable_fst)
    exact hmap (measurableSet_singleton ⊤).compl
  · have hm_next : Measurable (fun pξ : P × (ℕ → Z) ↦ (ℓ (pξ.2 (t + 1), pξ.1)).toReal) :=
      ENNReal.measurable_toReal.comp
        (hℓ.comp (((measurable_pi_apply (t + 1)).comp measurable_snd).prodMk measurable_fst))
    have hm_curr : Measurable (fun pξ : P × (ℕ → Z) ↦ (ℓ (pξ.2 t, pξ.1)).toReal) :=
      ENNReal.measurable_toReal.comp
        (hℓ.comp (((measurable_pi_apply t).comp measurable_snd).prodMk measurable_fst))
    have hm_next_z : Measurable (fun pξ : P × (ℕ → Z) ↦ pξ.2 (t + 1)) :=
      (measurable_pi_apply (t + 1)).comp measurable_snd
    have hm_curr_z : Measurable (fun pξ : P × (ℕ → Z) ↦ pξ.2 t) :=
      (measurable_pi_apply t).comp measurable_snd
    have hm_diff : Measurable (fun pξ : P × (ℕ → Z) ↦ pξ.2 (t + 1) - pξ.2 t) :=
      (continuous_sub (G := Z)).measurable.comp (hm_next_z.prodMk hm_curr_z)
    have hm_gap : Measurable (fun pξ : P × (ℕ → Z) ↦
        (ℓ (pξ.2 (t + 1), pξ.1)).toReal + (a.1 : ℝ) * ‖pξ.2 (t + 1) - pξ.2 t‖ ^ 2 -
          (ℓ (pξ.2 t, pξ.1)).toReal) :=
      (hm_next.add (((continuous_norm.measurable.comp hm_diff).pow_const 2).const_mul _)).sub
        hm_curr
    have hpre : descSet a t = (fun pξ : P × (ℕ → Z) ↦
        (ℓ (pξ.2 (t + 1), pξ.1)).toReal + (a.1 : ℝ) * ‖pξ.2 (t + 1) - pξ.2 t‖ ^ 2 -
          (ℓ (pξ.2 t, pξ.1)).toReal) ⁻¹' Set.Iic 0 := by
      ext pξ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, sub_nonpos, descSet]
    rw [hpre]
    exact hm_gap measurableSet_Iic

/-- Under `IsNonsmoothLoss ℓ`, the partial limiting subdifferential `partialSubdiff ℓ` is
closed-valued, Effros measurable, and has measurable effective domain (`Lemma 14.2`,
`sections/appendix.tex:L216-221`). -/
theorem lem_closed_valued_and_measurable {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ) :
    (∀ zp, IsClosed (partialSubdiff ℓ zp)) ∧
      MeasureTheory.IsEffrosMeasurable (partialSubdiff ℓ) ∧
      MeasurableSet (SetValuedMap.dom (partialSubdiff ℓ)) := by
  have hosc : Dynamics.IsOuterSemicontinuousOn (partialSubdiff ℓ) Set.univ :=
    (isNonsmoothLoss_iff.mp hℓ).2.2.2
  have hgr : IsClosed (SetValuedMap.graph (partialSubdiff ℓ)) :=
    Dynamics.isOuterSemicontinuousOn_univ_iff_isClosed_graph.mp hosc
  have hEffros : MeasureTheory.IsEffrosMeasurable (partialSubdiff ℓ) :=
    hosc.isEffrosMeasurable
  exact ⟨MeasureTheory.isClosed_apply_of_isClosed_graph hgr, hEffros, hEffros.measurableSet_dom⟩

/-- Under `IsNonsmoothLoss ℓ`, `partialSubdiff ℓ` satisfies `IsMeasurableSetValued`
(`Definition 14.1` and `Lemma 14.2`,
`sections/appendix.tex:L212-221`). -/
theorem isMeasurableSetValued_partialSubdiff {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ) :
    IsMeasurableSetValued (partialSubdiff ℓ) :=
  isMeasurableSetValued_iff_isEffrosMeasurable.mpr (lem_closed_valued_and_measurable hℓ).2.1

/-- Existence of a Borel measurable selection `v : dom (partialSubdiff ℓ) → ℝ^d` under
`IsNonsmoothLoss ℓ` (`Corollary 14.3`,
`sections/appendix.tex:L223-228`). -/
theorem cor_existence_measurable_selection {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ) :
    ∃ v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d),
      Measurable v ∧
        ∀ zp : SetValuedMap.dom (partialSubdiff ℓ), v zp ∈ partialSubdiff ℓ zp.1 :=
  MeasureTheory.exists_measurable_mem_dom_of_isClosed_graph
    (Dynamics.isOuterSemicontinuousOn_univ_iff_isClosed_graph.mp
      (isNonsmoothLoss_iff.mp hℓ).2.2.2)

private theorem extendSubdiffSel_of_not_mem {X Y : Type*} {Φ : X → Set Y}
    (v : SetValuedMap.dom Φ → Y) (y₀ : Y) {x : X} (hx : x ∉ SetValuedMap.dom Φ) :
    extendSubdiffSel v y₀ x = y₀ := by
  rw [extendSubdiffSel_def]
  dsimp only
  split_ifs
  rfl

/-- Extending a measurable selection `v : SetValuedMap.dom Φ → Y` by a default element `y₀ : Y`
outside a measurable effective domain `SetValuedMap.dom Φ` yields a measurable global map
`X → Y`. -/
theorem measurable_extendSubdiffSel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {Φ : X → Set Y} {v : SetValuedMap.dom Φ → Y} (y₀ : Y)
    (hdom : MeasurableSet (SetValuedMap.dom Φ)) (hv : Measurable v) :
    Measurable (extendSubdiffSel v y₀) := by
  have h_emb : MeasurableEmbedding (Subtype.val : SetValuedMap.dom Φ → X) :=
    MeasurableEmbedding.subtype_coe hdom
  intro A hA
  have himg : MeasurableSet (Subtype.val '' (v ⁻¹' A)) :=
    h_emb.measurableSet_image.mpr (hv hA)
  by_cases hy₀ : y₀ ∈ A
  · have hpre : extendSubdiffSel v y₀ ⁻¹' A =
        Subtype.val '' (v ⁻¹' A) ∪ (SetValuedMap.dom Φ)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
      by_cases hx : x ∈ SetValuedMap.dom Φ
      · simp only [hx, not_true_eq_false, or_false, extendSubdiffSel_of_mem v y₀ hx]
        exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩,
          fun ⟨⟨y, _⟩, hvy, hyx⟩ ↦ by subst hyx; exact hvy⟩
      · simp [hx, hy₀, extendSubdiffSel_of_not_mem v y₀ hx]
    rw [hpre]
    exact himg.union hdom.compl
  · have hpre : extendSubdiffSel v y₀ ⁻¹' A = Subtype.val '' (v ⁻¹' A) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      by_cases hx : x ∈ SetValuedMap.dom Φ
      · simp only [extendSubdiffSel_of_mem v y₀ hx]
        exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩,
          fun ⟨⟨y, _⟩, hvy, hyx⟩ ↦ by subst hyx; exact hvy⟩
      · exact ⟨fun h ↦ absurd (by rwa [extendSubdiffSel_of_not_mem v y₀ hx] at h) hy₀,
          fun ⟨⟨_, hy⟩, _, hyx⟩ ↦ absurd (hyx ▸ hy) hx⟩
    rw [hpre]
    exact himg

/-- Global Borel measurable extension of `Corollary 14.3`
(`\label{corollary:existence_measurable_selection}`, `sections/appendix.tex:L223-228`) mapping
all of `ℝ^d × ℝ^q` to `ℝ^d` and selecting a subgradient on `dom (partialSubdiff ℓ)`. -/
theorem cor_existence_measurable_selection_global {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ) :
    ∃ vExt : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin d),
      Measurable vExt ∧
        ∀ zp ∈ SetValuedMap.dom (partialSubdiff ℓ), vExt zp ∈ partialSubdiff ℓ zp := by
  obtain ⟨v, hv_meas, hv_mem⟩ := cor_existence_measurable_selection hℓ
  have hdom : MeasurableSet (SetValuedMap.dom (partialSubdiff ℓ)) :=
    (lem_closed_valued_and_measurable hℓ).2.2
  refine ⟨extendSubdiffSel v 0, measurable_extendSubdiffSel 0 hdom hv_meas, fun zp hzp ↦ ?_⟩
  rw [extendSubdiffSel_of_mem v 0 hzp]
  exact hv_mem ⟨zp, hzp⟩

/-- Measurability of the parametric relative-error event `setErr ℓ v` for any measurable selection
`v : SetValuedMap.dom (partialSubdiff ℓ) → ℝ^d` under `IsNonsmoothLoss ℓ` (`Lemma 7.3`,
`sections/theory.tex:L39-47`). -/
theorem lem_measurability_relative_error_condition {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hℓ : IsNonsmoothLoss ℓ) (hv : Measurable v) :
    MeasurableSet (setErr ℓ v) := by
  have hdom : MeasurableSet (SetValuedMap.dom (partialSubdiff ℓ)) :=
    (lem_closed_valued_and_measurable hℓ).2.2
  have hext : Measurable (extendSubdiffSel v (0 : EuclideanSpace ℝ (Fin d))) :=
    measurable_extendSubdiffSel 0 hdom hv
  let domSet : ℕ → Set (EuclideanSpace ℝ (Fin q) × (ℕ → EuclideanSpace ℝ (Fin d))) :=
    fun t ↦ {pξ | (pξ.2 t, pξ.1) ∈ SetValuedMap.dom (partialSubdiff ℓ)}
  let errSet : {b : ℚ // 0 < b} → ℕ →
      Set (EuclideanSpace ℝ (Fin q) × (ℕ → EuclideanSpace ℝ (Fin d))) :=
    fun b t ↦ {pξ | ‖extendSubdiffSel v 0 (pξ.2 (t + 1), pξ.1)‖ ≤
      (b.1 : ℝ) * ‖pξ.2 (t + 1) - pξ.2 t‖}
  have h_eq : setErr ℓ v =
      (⋂ t : ℕ, domSet t) ∩ (⋃ b : {b : ℚ // 0 < b}, ⋂ t : ℕ, errSet b t) := by
    ext ⟨p, ξ⟩
    simp only [mem_setErr_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, domSet, errSet]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨b, hb_pos, hb_err⟩
      obtain ⟨q', hq'_gt, _⟩ := exists_rat_btwn (lt_add_one b)
      have hq'_pos : 0 < q' := Rat.cast_pos.mp (hb_pos.trans hq'_gt)
      refine ⟨⟨q', hq'_pos⟩, fun t ↦ ?_⟩
      have hmul : b * ‖ξ (t + 1) - ξ t‖ ≤ (q' : ℝ) * ‖ξ (t + 1) - ξ t‖ :=
        mul_le_mul_of_nonneg_right hq'_gt.le (norm_nonneg _)
      exact (hb_err t).trans hmul
    · rintro ⟨⟨q', hq'⟩, hq'_err⟩
      exact ⟨(q' : ℝ), Rat.cast_pos.mpr hq', hq'_err⟩
  rw [h_eq]
  refine (MeasurableSet.iInter fun t ↦ ?_).inter
    (MeasurableSet.iUnion fun b ↦ MeasurableSet.iInter fun t ↦ ?_)
  · exact hdom.preimage (((measurable_pi_apply t).comp measurable_snd).prodMk measurable_fst)
  · have hm_sel : Measurable (fun pξ : EuclideanSpace ℝ (Fin q) ×
        (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ‖extendSubdiffSel v 0 (pξ.2 (t + 1), pξ.1)‖) :=
      continuous_norm.measurable.comp
        (hext.comp (((measurable_pi_apply (t + 1)).comp measurable_snd).prodMk measurable_fst))
    have hm_step : Measurable (fun pξ : EuclideanSpace ℝ (Fin q) ×
        (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        (b.1 : ℝ) * ‖pξ.2 (t + 1) - pξ.2 t‖) :=
      (continuous_norm.measurable.comp ((continuous_sub.measurable).comp
        (((measurable_pi_apply (t + 1)).comp measurable_snd).prodMk
          ((measurable_pi_apply t).comp measurable_snd)))).const_mul _
    have hpre : errSet b t =
        (fun pξ ↦ ‖extendSubdiffSel v 0 (pξ.2 (t + 1), pξ.1)‖ -
          (b.1 : ℝ) * ‖pξ.2 (t + 1) - pξ.2 t‖) ⁻¹' Set.Iic 0 := by
      ext pξ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, sub_nonpos, errSet]
    rw [hpre]
    exact (hm_sel.sub hm_step) measurableSet_Iic

/-- Measurability of the bounded-trajectory set `setBoundTilde : Set (ℕ → Z)`. -/
theorem measurableSet_setBoundTilde {Z : Type*}
    [NormedAddCommGroup Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] :
    MeasurableSet (setBoundTilde : Set (ℕ → Z)) := by
  have h_eq : (setBoundTilde : Set (ℕ → Z)) =
      ⋃ n : ℕ, ⋂ t : ℕ, (fun ξ : ℕ → Z ↦ ‖ξ t‖) ⁻¹' Set.Iic (n : ℝ) := by
    ext ξ
    simp only [mem_setBoundTilde_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_Iic]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, _, hc⟩
      obtain ⟨n, hn⟩ := exists_nat_ge c
      exact ⟨n, fun t ↦ (hc t).trans hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨(n : ℝ), Nat.cast_nonneg n, hn⟩
  rw [h_eq]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun t ↦ ?_
  exact (continuous_norm.measurable.comp (measurable_pi_apply t)) measurableSet_Iic

/-- Measurability of the parametric bounded-trajectory event
`setBound = Set.univ ×ˢ setBoundTilde` (`Lemma 7.4`, `sections/theory.tex:L52-59`). -/
theorem lem_bounded_sequences_are_measurable {P Z : Type*}
    [NormedAddCommGroup Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [MeasurableSpace P] :
    MeasurableSet (setBound : Set (P × (ℕ → Z))) := by
  rw [setBound_def]
  exact MeasurableSet.univ.prod measurableSet_setBoundTilde

/-- Every loss satisfying `IsNonsmoothLoss ℓ` is lower semicontinuous and hence Borel
measurable. -/
theorem IsNonsmoothLoss.measurable_loss {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    (hℓ : IsNonsmoothLoss ℓ) :
    Measurable ℓ :=
  (isNonsmoothLoss_iff.mp hℓ).2.1.measurable

/-- Measurability of the combined verifiable event
`setGood ℓ v = setDesc ℓ ∩ setErr ℓ v ∩ setBound` under `IsNonsmoothLoss ℓ` and
`Measurable v`. -/
theorem measurableSet_setGood {d q : ℕ}
    {ℓ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin q) → ℝ≥0∞}
    {v : SetValuedMap.dom (partialSubdiff ℓ) → EuclideanSpace ℝ (Fin d)}
    (hℓ : IsNonsmoothLoss ℓ) (hv : Measurable v) :
    MeasurableSet (setGood ℓ v) := by
  rw [setGood_def]
  exact ((lem_measurability_suff_desc_cond hℓ.measurable_loss).inter
    (lem_measurability_relative_error_condition hℓ hv)).inter
    lem_bounded_sequences_are_measurable

end ConditionEvents

end Papers.arxiv_2410_07704
