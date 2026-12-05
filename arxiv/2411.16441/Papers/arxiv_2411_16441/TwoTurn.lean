module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
public import Papers.arxiv_2411_16441.TwoTurnGateway

/-!
# Theorem 5.1 Two-Turn Sandwich Bounds and Remark 5.2 (Section 5)

This module completes the formalization of Section 5 (`sections/05_two_turn_bounds.tex`) of
`arXiv:2411.16441v3`, re-exporting `TwoTurnKernel`, `TwoTurnScaling`, `TwoTurnEuclidean`, and
`TwoTurnGateway` and proving:

1. **Exact Spatial Nearest-Gateway Law (`thm:two-turn-sandwich`, eq. `eq:SG`)**:
   - `theorem5_1_nearestGateway_survival` and `theorem5_1_nearestGateway_CDF` on any genuine
     spatial `IsTypicalPointPLCP` via Slivnyak–Mecke
     (`TauCeti.Probability.IsPoissonRandomMeasure.lintegral_mecke`).
2. **Remark 5.2 (`rem:bound-direction`)**:
   - `remark5_2_bound_direction_void` and `remark5_2_bound_direction_cdf`.
3. **Full Two-Turn Sandwich (`thm:two-turn-sandwich`, eq. `eq:two-turn-sandwich`)**:
   - `theorem5_1_twoTurn_sandwich`: $F_{\mathrm{P}}(t) \le F_{\mathrm{G}}(t) \le F_2(t) \le
     F_{\mathrm{E}}(t)$ on any `IsTypicalPointPLCP`, pure analytical corollary
     `theorem5_1_analytical_sandwich`, and non-vacuity witness
     `theorem5_1_twoTurn_sandwich_witness`.
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Theorem 5.1: Exact Spatial Nearest-Gateway Law (`eq:SG`) -/

/-- **Theorem 5.1 (Exact Spatial Nearest-Gateway Survival Law)** (`arXiv:2411.16441v3`,
Section 5, `thm:two-turn-sandwich`, eq. `eq:SG`):
On any genuine spatial `IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x` with $t \ge 0$,
$\mathbb{P}(D_{\mathrm{G}} > t) = S_{\mathrm{G}}(t)$. -/
theorem theorem5_1_nearestGateway_survival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (ht : 0 ≤ t) :
    P.real (nearestGatewayVoidEvent t Φ_L Φ_branches Φ_x) =
      nearestGatewaySurvival lam mu t := by
  classical
  have := h.isProbabilityMeasure
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  obtain ⟨E_G, hE_G, hEB_G, hE_G_iff⟩ := exists_nearestGatewayWitness t
  have hfin_B : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω) B < ∞ :=
    plcpDirectedMeasure_closedBall_lt_top mu h.isPlanarPoissonLineProcess t
  have hfin_box : ∀ᵐ ω ∂P, Φ_L ω (singleTurnBox t) < ∞ :=
    ae_singleTurnBox_lt_top h.isPlanarPoissonLineProcess t
  have hae_set : ∀ᵐ ω ∂P, nearestGatewayBranchReachableSet t (Φ_L ω) = {z | (Φ_L ω, z) ∈ E_G} := by
    filter_upwards [h.isPlanarPoissonLineProcess.ae_isSimple_full, hfin_box] with ω hsimp hbox
    exact hE_G_iff (Φ_L ω) hsimp.1 hbox
  have hae_inter :
      (nearestGatewayVoidEvent t Φ_L Φ_branches Φ_x : Set Ω) =ᵐ[P]
        ({ω | Φ_x ω (Icc (-t) t) = 0} ∩ {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E_G} = 0}) :=
    hae_set.mono fun ω hω ↦ by simp [nearestGatewayVoidEvent_eq, hω]
  rw [measureReal_congr hae_inter,
    indepFun_void_randomSet_xAxis h.isDirectedPoisson h.indepFun hB hfin_B hE_G hEB_G (-t) t,
    h.isLinePointProcess.void_prob_symmetric ht]
  have hvoid_E :
      P {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E_G} = 0} =
        ∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E_G}) : ℝ≥0∞)
          ∂P :=
    h.isDirectedPoisson.voidProb_randomSet_eq hB hfin_B hE_G hEB_G
  let evalClose : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ := fun p ↦
    if (p.2.restrict (singleTurnBox t)) univ < ∞ then
      (p.2.restrict (singleTurnBox t)) {q' | |q'.2| * |cos p.1.1| < |p.1.2| * |cos q'.1|}
    else 0
  have hm_close : Measurable evalClose :=
    (measurable_finEval_set _
      (isOpen_lt (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |p.2.2| * |cos p.1.1|)
        (by fun_prop : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ |p.1.2| * |cos p.2.1|)).measurableSet
      ).comp (measurable_fst.prodMk ((Measure.measurable_restrict_const
        (isCompact_singleTurnBox t).measurableSet).comp measurable_snd))
  let evalDir : Measure (ℝ × ℝ) → ℝ≥0∞ := fun η ↦
    if ((plcpDirectedMeasure mu η).restrict B) univ < ∞ then
      ((plcpDirectedMeasure mu η).restrict B) {z | (η, z) ∈ E_G}
    else 0
  have hm_dir : Measurable evalDir :=
    (measurable_finEval_set E_G hE_G).comp
      (measurable_id.prodMk ((Measure.measurable_restrict_const hB).comp
        (measurable_plcpDirectedMeasure mu)))
  let g : (ℝ × ℝ) × Measure (ℝ × ℝ) → ℝ≥0∞ := fun p ↦
    if p.1 ∈ hitBox t ∧ evalClose p = 0 then (ENNReal.expNeg (evalDir p.2) : ℝ≥0∞) else 0
  have hg_meas : Measurable g :=
    Measurable.ite
      (((measurableSet_hitBox t).preimage measurable_fst).inter
        (hm_close (measurableSet_singleton 0)))
      (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (hm_dir.comp measurable_snd)))
      measurable_const
  have hm_abs : Measurable (fun q : ℝ × ℝ ↦ |xAxisIntersectionCoord q.1 q.2|) :=
    continuous_abs.measurable.comp measurable_xAxisIntersectionCoord
  have huniq_abs : ∀ᵐ ω ∂P, ∀ s : ℝ,
      (Φ_L ω).map (fun q ↦ |xAxisIntersectionCoord q.1 q.2|) {s} ≤ 1 := by
    have : NullSingletonClass
        (ENNReal.ofReal (4 * lam) • (volume : Measure ℝ).restrict (Ioi 0)) :=
      ⟨fun x ↦ by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x),
          measure_mono_null inter_subset_left (measure_singleton x), mul_zero]⟩
    have : SigmaFinite (ENNReal.ofReal (4 * lam) • (volume : Measure ℝ).restrict (Ioi 0)) :=
      ⟨⟨⟨fun n ↦ Icc (-(n : ℝ)) n, fun _ ↦ trivial,
        fun n ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lt_of_le_of_lt (Measure.restrict_apply_le _ _) measure_Icc_lt_top),
        Set.ext fun x ↦ by
          simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
          obtain ⟨n, hn⟩ := exists_nat_ge |x|
          exact ⟨n, abs_le.mp hn⟩⟩⟩⟩
    exact (isPoissonRandomMeasure_absXAxisIntersectionCoord
      h.isPlanarPoissonLineProcess).ae_apply_singleton_le_one
  have hevalClose_eq : ∀ {η : Measure (ℝ × ℝ)} {q : ℝ × ℝ},
      η ((Ico 0 π)ᶜ ×ˢ univ) = 0 → η (singleTurnBox t) < ∞ → q ∈ hitBox t →
      evalClose (q, η) = η (strictCloserSet q) := fun {η q} hsupp hfin hq ↦ by
    have hq' := mem_hitBox_iff.mp hq
    have hlt : (η.restrict (singleTurnBox t)) univ < ∞ := by
      simpa [Measure.restrict_apply_univ] using hfin
    have hset_cl : {q' : ℝ × ℝ | |q'.2| * |cos q.1| < |q.2| * |cos q'.1|} = strictCloserSet q := by
      ext q'; simp [mem_strictCloserSet_raw_iff]
    simp only [evalClose, hlt, ↓reduceIte, hset_cl,
      Measure.restrict_apply (measurableSet_strictCloserSet q)]
    have hdiff : strictCloserSet q \ singleTurnBox t ⊆ (Ico 0 π)ᶜ ×ˢ univ := by
      rintro q' ⟨hcl, hnot⟩
      rw [mem_strictCloserSet_raw_iff] at hcl
      refine ⟨fun hang ↦ hnot (mem_singleTurnBox_iff.mpr ⟨⟨hang.1, hang.2.le⟩, abs_le.mp ?_⟩),
        mem_univ _⟩
      have hc : 0 < |cos q.1| := abs_pos.mpr hq'.2.1
      have h1 : |q'.2| * |cos q.1| < t * |cos q.1| :=
        hcl.trans_le ((mul_le_mul hq'.2.2 (abs_cos_le_one q'.1) (abs_nonneg _)
          (mul_nonneg ht hc.le)).trans_eq (mul_one _))
      exact (lt_of_mul_lt_mul_right h1 hc.le).le
    exact le_antisymm (measure_mono inter_subset_left) (by
      calc η (strictCloserSet q)
          ≤ η ((strictCloserSet q ∩ singleTurnBox t) ∪ (strictCloserSet q \ singleTurnBox t)) :=
            measure_mono fun x hx ↦ by
              by_cases h' : x ∈ singleTurnBox t <;> [exact Or.inl ⟨hx, h'⟩; exact Or.inr ⟨hx, h'⟩]
        _ ≤ η (strictCloserSet q ∩ singleTurnBox t) + η (strictCloserSet q \ singleTurnBox t) :=
            measure_union_le _ _
        _ = η (strictCloserSet q ∩ singleTurnBox t) := by
            rw [measure_mono_null hdiff hsupp, add_zero])
  have hevalDir_eq : ∀ {η : Measure (ℝ × ℝ)}, plcpDirectedMeasure mu η B < ∞ →
      evalDir η = plcpDirectedMeasure mu η {z | (η, z) ∈ E_G} := fun {η} hfin ↦ by
    have hlt : ((plcpDirectedMeasure mu η).restrict B) univ < ∞ := by
      simpa [Measure.restrict_apply_univ] using hfin
    have hsub_B : {z | (η, z) ∈ E_G} ⊆ B := fun z hz ↦ (hEB_G hz).2
    have hmeas_Eη : MeasurableSet {z | (η, z) ∈ E_G} := measurable_prodMk_left hE_G
    dsimp only [evalDir]
    simp only [hlt, ↓reduceIte]
    rw [Measure.restrict_apply hmeas_Eη, inter_eq_left.mpr hsub_B]
  have hLHS :
      (∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E_G}) : ℝ≥0∞) ∂P) =
        P {ω | Φ_L ω (hitBox t) = 0} + ∫⁻ ω, ∫⁻ q, g (q, Φ_L ω) ∂Φ_L ω ∂P := by
    have hA₀_meas : MeasurableSet {ω | Φ_L ω (hitBox t) = 0} :=
      ((Measure.measurable_coe (measurableSet_hitBox t)).comp
        h.isPlanarPoissonLineProcess.measurable) (measurableSet_singleton 0)
    have hsplit_ae : ∀ᵐ ω ∂P,
        (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E_G}) : ℝ≥0∞) =
          ({ω | Φ_L ω (hitBox t) = 0}).indicator (1 : Ω → ℝ≥0∞) ω +
            ∫⁻ q, g (q, Φ_L ω) ∂Φ_L ω := by
      filter_upwards [h.isPlanarPoissonLineProcess.ae_isSimple_full, hfin_B, hfin_box, hae_set,
        huniq_abs] with ω hsimp hBfin hbox hset huniq
      rcases hsimp with ⟨hint, hsig, hle1, hsupp, hpi2, _⟩
      have htsum : (∫⁻ q, g (q, Φ_L ω) ∂Φ_L ω) =
          ∑' q : (Φ_L ω).positiveSingletons, g ((q : ℝ × ℝ), Φ_L ω) :=
        lintegral_eq_tsum_of_isSimple hint hle1
          (hg_meas.comp (measurable_id.prodMk measurable_const))
      by_cases h0 : Φ_L ω (hitBox t) = 0
      · rw [indicator_of_mem h0]
        have hsum0 : (∫⁻ q, g (q, Φ_L ω) ∂Φ_L ω) = 0 := by
          rw [htsum, tsum_eq_zero_iff]; intro q
          have hnot : (q : ℝ × ℝ) ∉ hitBox t := fun hmem ↦
            absurd ((hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp q.2)).trans
              ((measure_mono (singleton_subset_iff.mpr hmem)).trans h0.le)) (by norm_num)
          simp only [g, hnot, false_and, ↓reduceIte]
        have hempty : nearestGatewayBranchReachableSet t (Φ_L ω) = ∅ := by
          ext z; simp only [nearestGatewayBranchReachableSet_eq_union, mem_union,
            mem_empty_iff_false, iff_false]
          rintro (h1 | h2)
          · rw [singleTurnBranchReachableSet_def] at h1
            obtain ⟨q, _, hmq, hrel⟩ := h1
            rw [singleTurnBranchRel_def] at hrel
            obtain ⟨hq_ang, hq_cos⟩ := atom_mem_Ico_and_cos_ne_zero hsupp hpi2 hmq
            have hq_hit : q ∈ hitBox t :=
              mem_hitBox_iff.mpr ⟨hq_ang, hq_cos, by linarith [hrel.2.1, abs_nonneg (z 1)]⟩
            exact absurd (hmq.trans ((measure_mono (singleton_subset_iff.mpr hq_hit)).trans h0.le))
              (by norm_num)
          · rw [mem_nearestGatewaySecondStepSet_iff] at h2
            obtain ⟨n, q₁, _, q₂, _, hmq₁, _, _, hrel⟩ := h2
            obtain ⟨hq₁_ang, hq₁_cos⟩ := atom_mem_Ico_and_cos_ne_zero hsupp hpi2 hmq₁
            have hlen := (mem_twoTurnPairRelN_iff (twoTurnPairRelN_cos_ge hrel)
              (twoTurnPairRelN_sin_ge hrel) (twoTurnPairRelN_mem_line hrel)).mp hrel
            have hq₁_hit : q₁ ∈ hitBox t := by
              rw [mem_hitBox_iff]
              refine ⟨hq₁_ang, hq₁_cos, ?_⟩
              have hx_le : |xAxisIntersectionCoord q₁.1 q₁.2| ≤ t := by
                linarith [dist_nonneg (x := xAxisEmbed (xAxisIntersectionCoord q₁.1 q₁.2))
                  (y := lineIntersection q₁.1 q₁.2 q₂.1 q₂.2),
                  dist_nonneg (x := lineIntersection q₁.1 q₁.2 q₂.1 q₂.2) (y := z)]
              rwa [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ (abs_pos.mpr hq₁_cos)] at hx_le
            exact absurd
              (hmq₁.trans ((measure_mono (singleton_subset_iff.mpr hq₁_hit)).trans h0.le))
              (by norm_num)
        rw [hsum0, add_zero, ← hset, hempty, measure_empty, ENNReal.expNeg_zero, ENNReal.coe_one]
        rfl
      · rw [indicator_of_notMem h0, zero_add, htsum]
        have hF_fin : ((Φ_L ω).positiveSingletons ∩ hitBox t).Finite :=
          (positiveSingletons_inter_finite_of_lt_top hint hbox).subset
            (inter_subset_inter_right _ (hitBox_subset_singleTurnBox ht))
        have hF_ne : ((Φ_L ω).positiveSingletons ∩ hitBox t).Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          refine h0 ?_
          rw [hint.eq_sum_smul_dirac, Measure.sum_apply _ (measurableSet_hitBox t),
            tsum_eq_zero_iff]
          intro q
          have hnot : (q : ℝ × ℝ) ∉ hitBox t := fun hm ↦ by
            have hmem : (q : ℝ × ℝ) ∈ (Φ_L ω).positiveSingletons ∩ hitBox t := ⟨q.2, hm⟩
            rw [hemp] at hmem; exact hmem
          simp [Measure.dirac_apply' _ (measurableSet_hitBox t), hnot]
        obtain ⟨qStar, hqStar_fin, hqStar_min_fin⟩ :=
          Finset.exists_min_image hF_fin.toFinset
            (fun q : ℝ × ℝ ↦ |xAxisIntersectionCoord q.1 q.2|)
            (hF_fin.toFinset_nonempty.mpr hF_ne)
        have hqStar_mem : qStar ∈ (Φ_L ω).positiveSingletons ∩ hitBox t :=
          hF_fin.mem_toFinset.mp hqStar_fin
        have hqStar_min : ∀ q ∈ (Φ_L ω).positiveSingletons ∩ hitBox t,
            |xAxisIntersectionCoord qStar.1 qStar.2| ≤ |xAxisIntersectionCoord q.1 q.2| :=
          fun q hq ↦ hqStar_min_fin q (hF_fin.mem_toFinset.mpr hq)
        have hqStar_box := mem_hitBox_iff.mp hqStar_mem.2
        have hqStar_cl : Φ_L ω (strictCloserSet qStar) = 0 := by
          rw [hint.eq_sum_smul_dirac, Measure.sum_apply _ (measurableSet_strictCloserSet qStar),
            tsum_eq_zero_iff]
          intro q'
          have hnot : (q' : ℝ × ℝ) ∉ strictCloserSet qStar := fun hcl ↦ by
            obtain ⟨hq'_ang, hq'_cos⟩ := atom_mem_Ico_and_cos_ne_zero hsupp hpi2
              (hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp q'.2))
            have hlt := (mem_strictCloserSet_iff hqStar_box.2.1 hq'_cos).mp hcl
            have hst_star : |xAxisIntersectionCoord qStar.1 qStar.2| ≤ t := by
              rw [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ (abs_pos.mpr hqStar_box.2.1)]
              exact hqStar_box.2.2
            have hq'_hit : (q' : ℝ × ℝ) ∈ hitBox t := by
              rw [mem_hitBox_iff]
              refine ⟨hq'_ang, hq'_cos, ?_⟩
              have : |xAxisIntersectionCoord (q' : ℝ × ℝ).1 (q' : ℝ × ℝ).2| ≤ t :=
                hlt.le.trans hst_star
              rwa [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ (abs_pos.mpr hq'_cos)] at this
            linarith [hqStar_min (q' : ℝ × ℝ) ⟨q'.2, hq'_hit⟩]
          simp [Measure.dirac_apply' _ (measurableSet_strictCloserSet qStar), hnot]
        rw [tsum_eq_single (⟨qStar, hqStar_mem.1⟩ : (Φ_L ω).positiveSingletons)]
        · dsimp only [g]
          rw [hevalClose_eq hsupp hbox hqStar_mem.2, hevalDir_eq hBfin]
          simp only [hqStar_mem.2, hqStar_cl, and_self, ↓reduceIte]
        · intro q' hne; dsimp only [g]
          by_cases hhit : (q' : ℝ × ℝ) ∈ hitBox t
          · have hhit' := mem_hitBox_iff.mp hhit
            rw [hevalClose_eq hsupp hbox hhit]
            have hne_val : (q' : ℝ × ℝ) ≠ qStar := fun heq ↦ hne (Subtype.ext heq)
            have hne_abs : |xAxisIntersectionCoord (q' : ℝ × ℝ).1 (q' : ℝ × ℝ).2| ≠
                |xAxisIntersectionCoord qStar.1 qStar.2| := fun heq ↦ by
              let s0 := |xAxisIntersectionCoord qStar.1 qStar.2|
              have h2 : (2 : ℝ≥0∞) ≤
                  (Φ_L ω).map (fun q ↦ |xAxisIntersectionCoord q.1 q.2|) {s0} := by
                rw [Measure.map_apply hm_abs (measurableSet_singleton s0)]
                have h1a := hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp q'.2)
                have h1b := hint.one_le_apply
                  ((Measure.mem_positiveSingletons_iff _ _).mp hqStar_mem.1)
                calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
                  _ ≤ Φ_L ω {(q' : ℝ × ℝ)} + Φ_L ω {qStar} := add_le_add h1a h1b
                  _ = Φ_L ω {(q' : ℝ × ℝ), qStar} := by
                    rw [← singleton_union, measure_union (disjoint_singleton.mpr hne_val)
                      (measurableSet_singleton _)]
                  _ ≤ Φ_L ω ((fun q ↦ |xAxisIntersectionCoord q.1 q.2|) ⁻¹' {s0}) :=
                    measure_mono (by rintro x (rfl | rfl) <;> [exact heq; rfl])
              exact absurd (h2.trans (huniq s0)) (by norm_num)
            have hlt := lt_of_le_of_ne (hqStar_min (q' : ℝ × ℝ) ⟨q'.2, hhit⟩) hne_abs.symm
            have hpos_cl : Φ_L ω (strictCloserSet (q' : ℝ × ℝ)) ≠ 0 := fun hcl0 ↦
              absurd ((hint.one_le_apply
                ((Measure.mem_positiveSingletons_iff _ _).mp hqStar_mem.1)).trans
                ((measure_mono (singleton_subset_iff.mpr
                  ((mem_strictCloserSet_iff hhit'.2.1 hqStar_box.2.1).mpr hlt))).trans hcl0.le))
                (by norm_num)
            simp [hhit, hpos_cl]
          · simp [hhit]
    rw [lintegral_congr_ae hsplit_ae, lintegral_add_left (measurable_one.indicator hA₀_meas),
      lintegral_indicator_one hA₀_meas]
  have hMecke := h.isPlanarPoissonLineProcess.isPoissonRandomMeasure.lintegral_mecke hg_meas
  have hPA₀ : P {ω | Φ_L ω (hitBox t) = 0} = ENNReal.ofReal (exp (-4 * lam * t)) := by
    have hae_eq : ({ω | Φ_L ω (hitBox t) = 0} : Set Ω) =ᵐ[P]
        {ω | (Φ_L ω).map (fun q ↦ |xAxisIntersectionCoord q.1 q.2|) (Icc 0 t) = 0} := by
      filter_upwards [h.isPlanarPoissonLineProcess.ae_isSimple_full] with ω hsimp
      rcases hsimp with ⟨hint, _, _, hsupp, hpi2, _⟩
      rw [Measure.map_apply hm_abs measurableSet_Icc]
      have hsymm (A B : Set (ℝ × ℝ))
          (hAB : ∀ q ∈ (Φ_L ω).positiveSingletons, q ∈ A ↔ q ∈ B)
          (hA : MeasurableSet A) (hB : MeasurableSet B) : Φ_L ω A = Φ_L ω B := by
        rw [hint.eq_sum_smul_dirac, Measure.sum_apply _ hA, Measure.sum_apply _ hB]
        refine tsum_congr fun q ↦ ?_
        rw [smul_apply, smul_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hB]
        by_cases hqA : (q : ℝ × ℝ) ∈ A
        · rw [indicator_of_mem hqA, indicator_of_mem ((hAB q q.2).mp hqA)]
        · rw [indicator_of_notMem hqA, indicator_of_notMem (mt (hAB q q.2).mpr hqA)]
      have heq : Φ_L ω (hitBox t) =
          Φ_L ω ((fun q : ℝ × ℝ ↦ |xAxisIntersectionCoord q.1 q.2|) ⁻¹' Icc 0 t) :=
        hsymm _ _ (fun q hq ↦ by
          obtain ⟨hq_ang, hq_cos⟩ := atom_mem_Ico_and_cos_ne_zero hsupp hpi2
            (hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq))
          rw [mem_hitBox_iff, mem_preimage, mem_Icc, xAxisIntersectionCoord_def, abs_div,
            div_le_iff₀ (abs_pos.mpr hq_cos)]
          exact ⟨fun h1 ↦ ⟨div_nonneg (abs_nonneg _) (abs_nonneg _), h1.2.2⟩,
            fun h1 ↦ ⟨hq_ang, hq_cos, h1.2⟩⟩)
          (measurableSet_hitBox t) (hm_abs measurableSet_Icc)
      rw [heq]
    rw [measure_congr hae_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← Measure.real_def,
      isPlanarPoissonLineProcess_absXAxis_void h.isPlanarPoissonLineProcess ht]
  have hRHS_mecke :
      (∫⁻ q, ∫⁻ ω, g (q, Φ_L ω + Measure.dirac q) ∂P ∂def1PlpIntensity lam) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..t,
          4 * lam * exp (-4 * lam * s) *
            ((1 / 2) * ∫ γ in (0 : ℝ)..π,
              exp (-2 * mu * (t - s)) * exp (-lam * gatewayKernelK mu t s γ) * sin γ)) := by
    rw [← lintegral_hitBox_nearestGateway_eq h.lam_nonneg h.mu_nonneg ht,
      ← lintegral_indicator (measurableSet_hitBox t)]
    refine lintegral_congr_ae ?_
    have hnull_r0 : ∀ᵐ q ∂def1PlpIntensity lam, q.2 ≠ 0 := by
      rw [ae_iff, def1PlpIntensity_def]
      refine measure_mono_null (t := (univ : Set ℝ) ×ˢ ({0} : Set ℝ))
        (fun q hq ↦ ⟨mem_univ _, by simpa using hq⟩) ?_
      rw [smul_apply, smul_eq_mul, Measure.prod_prod]
      simp
    filter_upwards [hnull_r0] with q hqr0
    by_cases hq : q ∈ hitBox t
    · have hq' := mem_hitBox_iff.mp hq
      rw [indicator_of_mem hq]
      have hq_xne : xAxisIntersectionCoord q.1 q.2 ≠ 0 := by
        rw [xAxisIntersectionCoord_def]; exact div_ne_zero hqr0 hq'.2.1
      have hae_ω : ∀ᵐ ω ∂P,
          g (q, Φ_L ω + Measure.dirac q) =
            if (Φ_L ω + Measure.dirac q) (strictCloserSet q) = 0 then
              (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω + Measure.dirac q)
                {z | (Φ_L ω + Measure.dirac q, z) ∈ E_G}) : ℝ≥0∞)
            else 0 := by
        filter_upwards [h.isPlanarPoissonLineProcess.ae_isSimple_full, hfin_B, hfin_box]
          with ω hsimp hBfin hbox
        have hsupp_μ : (Φ_L ω + Measure.dirac q) ((Ico 0 π)ᶜ ×ˢ univ) = 0 := by
          simp [hsimp.2.2.2.1,
            Measure.dirac_apply' _ (measurableSet_Ico.compl.prod MeasurableSet.univ), hq'.1]
        have hbox_μ : (Φ_L ω + Measure.dirac q) (singleTurnBox t) < ∞ :=
          ENNReal.add_lt_top.mpr ⟨hbox, measure_lt_top (Measure.dirac q) _⟩
        have hBfin_μ : plcpDirectedMeasure mu (Φ_L ω + Measure.dirac q) B < ∞ := by
          rw [plcpDirectedMeasure_apply mu _ hB, lintegral_add_measure,
            lintegral_dirac' _ (Geometry.measurable_planarChordLengthENN hB), mul_add]
          refine ENNReal.add_lt_top.mpr ⟨by rwa [← plcpDirectedMeasure_apply mu _ hB],
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩
          rw [planarChordLengthENN_closedBall_any ht q.1 q.2]
          split_ifs
          · exact ENNReal.ofReal_lt_top
          · exact ENNReal.zero_lt_top
        dsimp only [g]; rw [hevalClose_eq hsupp_μ hbox_μ hq, hevalDir_eq hBfin_μ]; simp [hq]
      rw [lintegral_congr_ae hae_ω,
        mecke_inner_gateway_eq h.isPlanarPoissonLineProcess h.mu_nonneg ht hE_G hE_G_iff hq hq_xne]
    · rw [indicator_of_notMem hq]; simp only [g, hq, false_and, ↓reduceIte, lintegral_zero]
  rw [Measure.real, hvoid_E, hLHS, hMecke, hPA₀, hRHS_mecke]
  set I := ∫ s in (0 : ℝ)..t,
    4 * lam * exp (-4 * lam * s) *
      ((1 / 2) * ∫ γ in (0 : ℝ)..π,
        exp (-2 * mu * (t - s)) * exp (-lam * gatewayKernelK mu t s γ) * sin γ)
  have hI_nn : 0 ≤ I :=
    intervalIntegral.integral_nonneg ht fun s _ ↦
      mul_nonneg (by positivity [h.lam_nonneg]) (mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg pi_pos.le fun γ hγ ↦
          mul_nonneg (by positivity) (sin_nonneg_of_mem_Icc hγ)))
  rw [← ENNReal.ofReal_add (exp_pos _).le hI_nn,
    ENNReal.toReal_ofReal (add_nonneg (exp_pos _).le hI_nn), mul_add, ← Real.exp_add,
    nearestGatewaySurvival_def]
  congr 1
  · congr 1; ring
  · dsimp only [I]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hfac : exp (-(2 * mu * t)) * (4 * lam * exp (-4 * lam * s) *
        ((1 / 2) * ∫ γ in (0 : ℝ)..π,
          exp (-2 * mu * (t - s)) * exp (-lam * gatewayKernelK mu t s γ) * sin γ)) =
        4 * lam * exp (-4 * lam * s) *
          ((1 / 2) * (exp (-(2 * mu * t)) * ∫ γ in (0 : ℝ)..π,
            exp (-2 * mu * (t - s)) * exp (-lam * gatewayKernelK mu t s γ) * sin γ)) := by ring
    rw [hfac, ← intervalIntegral.integral_const_mul]; congr 2
    refine intervalIntegral.integral_congr fun γ _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]; congr 2; congr 1; ring

/-- **Theorem 5.1 (Exact Spatial Nearest-Gateway CDF)** (`arXiv:2411.16441v3`, Section 5,
`thm:two-turn-sandwich`, eq. `eq:SG`). -/
theorem theorem5_1_nearestGateway_CDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (ht : 0 ≤ t) :
    P.real (nearestGatewayReachEvent t Φ_L Φ_branches Φ_x) =
      nearestGatewayCDF lam mu t := by
  obtain ⟨E_G, hE_G, hEB_G, hE_G_iff⟩ := exists_nearestGatewayWitness t
  have hae_set : ∀ᵐ ω ∂P, nearestGatewayBranchReachableSet t (Φ_L ω) = {z | (Φ_L ω, z) ∈ E_G} := by
    filter_upwards [h.isPlanarPoissonLineProcess.ae_isSimple_full,
      ae_singleTurnBox_lt_top h.isPlanarPoissonLineProcess t] with ω hsimp hbox
    exact hE_G_iff (Φ_L ω) hsimp.1 hbox
  rw [nearestGatewayReachEvent_eq,
    reachEvent_prob_eq_one_sub_voidEvent h (nearestGatewayBranchReachableSet t) hE_G hEB_G
      (plcpDirectedMeasure_closedBall_lt_top mu h.isPlanarPoissonLineProcess t) hae_set,
    ← nearestGatewayVoidEvent_eq, theorem5_1_nearestGateway_survival h ht,
    nearestGatewayCDF_eq_one_sub]

/-! ## Remark 5.2 (Bound Direction) and Theorem 5.1 Full Two-Turn Sandwich -/

/-- **Remark 5.2 (Bound direction — void probability)** (`arXiv:2411.16441v3`,
`rem:bound-direction`): Restricting admissible paths (`A_sub ⊆ A_sup`) increases the void
probability $\mathbb{P}(\Phi(A_{\mathrm{sup}}) = 0) \le \mathbb{P}(\Phi(A_{\mathrm{sub}}) = 0)$.
-/
theorem remark5_2_bound_direction_void {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsFiniteMeasure P] (Φ : Ω → Measure X)
    {A_sub A_sup : Set X} (hsub : A_sub ⊆ A_sup) :
    P.real {ω | Φ ω A_sup = 0} ≤ P.real {ω | Φ ω A_sub = 0} :=
  measureReal_mono fun _ hω ↦ measure_mono_null hsub hω

/-- **Remark 5.2 (Bound direction — CDF)** (`arXiv:2411.16441v3`, `rem:bound-direction`):
Restricting admissible paths (`A_sub ⊆ A_sup`) yields a *lower* bound on the CDF. -/
theorem remark5_2_bound_direction_cdf {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsFiniteMeasure P] (Φ : Ω → Measure X)
    {A_sub A_sup : Set X} (hsub : A_sub ⊆ A_sup) :
    1 - P.real {ω | Φ ω A_sub = 0} ≤ 1 - P.real {ω | Φ ω A_sup = 0} := by
  linarith [remark5_2_bound_direction_void P Φ hsub]

/-- **Theorem 5.1 (Full Two-Turn Sandwich Inequality)** (`arXiv:2411.16441v3`, Section 5,
`thm:two-turn-sandwich`, eq. `eq:two-turn-sandwich`):
On any `IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x` with $\mu > 0$ and $t \ge 0$,
$F_{\mathrm{P}}(t) \le F_{\mathrm{G}}(t) \le F_2(t) \le F_{\mathrm{E}}(t)$. -/
theorem theorem5_1_twoTurn_sandwich {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (hmu : 0 < mu) (ht : 0 ≤ t) :
    typicalPointCDF lam mu t ≤ nearestGatewayCDF lam mu t ∧
      nearestGatewayCDF lam mu t ≤ P.real (twoTurnReachEvent t Φ_L Φ_branches Φ_x) ∧
      P.real (twoTurnReachEvent t Φ_L Φ_branches Φ_x) ≤ euclideanPalmCDF lam mu t := by
  have := h.isProbabilityMeasure
  rw [← theorem3_1_typicalPoint_CDF h hmu ht, ← theorem5_1_nearestGateway_CDF h ht,
    ← theorem5_1_euclideanPalm_CDF h ht, nearestGatewayReachEvent_eq, twoTurnReachEvent_eq]
  refine ⟨measureReal_mono ?_, measureReal_mono ?_, measureReal_mono ?_⟩
  · rintro ω (hx | hb)
    · exact Or.inl hx
    · exact Or.inr fun h0 ↦
        hb (measure_mono_null (singleTurnBranchReachableSet_subset_nearestGateway t (Φ_L ω)) h0)
  · rintro ω (hx | hb)
    · exact Or.inl hx
    · exact Or.inr fun h0 ↦
        hb (measure_mono_null (nearestGatewayBranchReachableSet_subset_twoTurn t (Φ_L ω)) h0)
  · rintro ω (hx | hb)
    · exact Or.inl hx
    · exact Or.inr fun h0 ↦
        hb (measure_mono_null (twoTurnBranchReachableSet_subset_closedBall t (Φ_L ω)) h0)

/-- Pure analytical two-turn sandwich $F_{\mathrm{P}}(t) \le F_{\mathrm{G}}(t) \le
F_{\mathrm{E}}(t)$ for all $\lambda \ge 0$, $\mu > 0$, and $t \ge 0$. -/
theorem theorem5_1_analytical_sandwich {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (ht : 0 ≤ t) :
    typicalPointCDF lam mu t ≤ nearestGatewayCDF lam mu t ∧
      nearestGatewayCDF lam mu t ≤ euclideanPalmCDF lam mu t := by
  obtain ⟨Ω, _, P, Φ_L, Φ_branches, Φ_x, hPLCP⟩ := exists_typicalPointPLCP hlam hmu.le
  obtain ⟨h1, h2, h3⟩ := theorem5_1_twoTurn_sandwich hPLCP hmu ht
  exact ⟨h1, h2.trans h3⟩

/-- Non-vacuity witness instantiating **Theorem 5.1** on a genuine spatial `IsTypicalPointPLCP`
with $\lambda = 1$, $\mu = 1$, $t = 1$. -/
theorem theorem5_1_twoTurn_sandwich_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φ_L : Ω → Measure (ℝ × ℝ))
      (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
      (Φ_x : Ω → Measure ℝ),
      IsTypicalPointPLCP P 1 1 Φ_L Φ_branches Φ_x ∧
        typicalPointCDF 1 1 1 ≤ nearestGatewayCDF 1 1 1 ∧
        nearestGatewayCDF 1 1 1 ≤ P.real (twoTurnReachEvent 1 Φ_L Φ_branches Φ_x) ∧
        P.real (twoTurnReachEvent 1 Φ_L Φ_branches Φ_x) ≤ euclideanPalmCDF 1 1 1 := by
  obtain ⟨Ω, mΩ, P, Φ_L, Φ_branches, Φ_x, hPLCP⟩ :=
    exists_typicalPointPLCP (lam := 1) (mu := 1) (by norm_num) (by norm_num)
  exact ⟨Ω, mΩ, P, Φ_L, Φ_branches, Φ_x, hPLCP,
    theorem5_1_twoTurn_sandwich hPLCP (by norm_num) (by norm_num)⟩

end Papers.arxiv_2411_16441
