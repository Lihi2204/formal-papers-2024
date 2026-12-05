module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.Convergence
public import Papers.arxiv_2409_01413.StochasticCounterexampleDyn

/-!
# Stochastic Counterexample to Theorem 4 Part 1 Without Support Stabilization

This module proves in Lean with standard axioms that the gradient-norm convergence conclusion
of Theorem 4 Part 1 (`\eqref{eq:limconv}`,
`ae_tendsto_norm_subspaceProj_gradient_zero_of_eventually_subset` and
`ae_tendsto_norm_subspaceProj_gradient_zero_of_firstOrderAccuracy`) fails without the support
stabilization assumption, even on a genuine adapted `K = 1` two-stage stochastic process with
probabilistic first-order accuracy, probabilistic subspace accuracy, and all Theorem 3/4
parameter bounds satisfied, building on `StochasticCounterexampleSetup` and
`StochasticCounterexampleDyn`.

## Main results

* `errata_thm3_no_support_stabilization_stochastic`: exhibits a smooth bounded objective `f`,
  threshold probability `p ∈ (0, 1)`, and an adapted `1`-sparse two-stage process satisfying
  `IsAdaptedSubspacePIHT`, `HasBoundedSmoothTrajectory`, `HasProbabilisticFirstOrderAccuracy`,
  `HasProbabilisticSubspaceAccuracy`, and all Theorem 3/4 parameter inequalities with
  `driftThreshold ≤ p < 1`, for which `‖subspaceProj (I k ω) (gradient f (X k ω))‖` fails
  to converge to `0` on an event of probability at least `1 / 2` (and hence fails almost-sure
  convergence).
-/

public section

namespace Papers.arxiv_2409_01413

open Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal ENNReal Papers.arxiv_2409_01413

section Probability

private lemma hasProbabilisticFirstOrderAccuracy_ce (R₀ : ℕ) (p : unitInterval) :
    HasProbabilisticFirstOrderAccuracy (twoStageCoinMeasure p p) twoStageFiltration
      ceObj (ceX R₀) (ceG R₀) (ceDelta R₀) (ceI R₀) (ceF0 R₀) (ceFs R₀)
      (1 / 2) p p 0 (1 / 2) 1 := by
  rw [hasProbabilisticFirstOrderAccuracy_def]
  intro k
  let A : Set (ℕ → Bool) :=
    {ω | IsFirstOrderAccurate (1 / 2) 1 (ceDelta R₀ k ω) ceObj (ceX R₀ k ω) (ceG R₀ k ω)}
  let B : Set (ℕ → Bool) :=
    {ω | IsFuncEstimateAccurate 0 (ceDelta R₀ k ω) ceObj (ceX R₀ k ω)
      (subspaceClippedTrialPoint (1 / 2) (ceDelta R₀ k ω) (ceI R₀ k ω)
        (ceX R₀ k ω) (ceG R₀ k ω)) (ceF0 R₀ k ω) (ceFs R₀ k ω)}
  have hAm : @MeasurableSet _ (twoStageFiltration.mid k) A := by
    rw [twoStageFiltration_mid_apply]
    refine measurableSet_of_dependsOnLt (m := 2 * k + 1) fun ω₁ ω₂ h ↦ ?_
    have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
    simp only [A, Set.mem_ofPred_eq, ceDelta_dependsOnLt R₀ k ω₁ ω₂ hk,
      ceX_dependsOnLt R₀ k ω₁ ω₂ hk, ceG_dependsOnLt R₀ k ω₁ ω₂ h]
  have hBm : @MeasurableSet _ (twoStageFiltration.start (k + 1)) B := by
    rw [twoStageFiltration_start_apply]
    refine measurableSet_of_dependsOnLt (m := 2 * (k + 1)) fun ω₁ ω₂ h ↦ ?_
    have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
    have hk1 : ∀ j < 2 * k + 1, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
    simp only [B, Set.mem_ofPred_eq, ceDelta_dependsOnLt R₀ k ω₁ ω₂ hk,
      ceI_dependsOnLt R₀ k ω₁ ω₂ hk, ceX_dependsOnLt R₀ k ω₁ ω₂ hk,
      ceG_dependsOnLt R₀ k ω₁ ω₂ hk1, ceF0_dependsOnLt R₀ k ω₁ ω₂ h,
      ceFs_dependsOnLt R₀ k ω₁ ω₂ h]
  have hAsub : {ω | ω (2 * k) = true} ⊆ A := by
    intro ω hω
    change ω (2 * k) = true at hω
    have hG : ceG R₀ k ω = gradient ceObj (ceX R₀ k ω) := by
      by_cases hI : ceI R₀ k ω = {1}
      · have hx0 : ceX R₀ k ω = 0 := by
          rw [ceI_def] at hI
          split_ifs at hI with hcond
          · exact hcond.1
          · simp at hI
        rw [ceG_def, ite_eq_left_iff.mpr (fun h ↦ absurd hI h), hx0, gradient_ceObj]
        simp [Real.cos_zero]
      · simp [ceG_def, hI, hω]
    change IsFirstOrderAccurate (1 / 2) 1 (ceDelta R₀ k ω) ceObj (ceX R₀ k ω) (ceG R₀ k ω)
    rw [hG]
    exact isFirstOrderAccurate_ceObj_grad (ceDelta R₀ k ω) (ceX R₀ k ω)
  have hBsub : {ω | ω (2 * k + 1) = true} ⊆ B := by
    intro ω hω
    change ω (2 * k + 1) = true at hω
    change IsFuncEstimateAccurate 0 (ceDelta R₀ k ω) ceObj (ceX R₀ k ω) _ (ceF0 R₀ k ω)
      (ceFs R₀ k ω)
    rw [isFuncEstimateAccurate_iff]
    simp [ceF0_def, ceFs_def, hω]
  exact ⟨hAm, hBm,
    condExp_indicator_ge_of_coin_even_subset p p k hAm hAsub,
    condExp_indicator_ge_of_coin_odd_subset p p k hBm hBsub⟩

private lemma hasProbabilisticSubspaceAccuracy_ce (R₀ : ℕ) (p : unitInterval) :
    HasProbabilisticSubspaceAccuracy (twoStageCoinMeasure p p) twoStageFiltration
      ceObj (ceX R₀) (ceG R₀) (ceDelta R₀) (ceI R₀) (ceF0 R₀) (ceFs R₀)
      (1 / 2) p p 0 (1 / 2) 1 := by
  have hFO := hasProbabilisticFirstOrderAccuracy_ce R₀ p
  rw [hasProbabilisticFirstOrderAccuracy_def] at hFO
  rw [hasProbabilisticSubspaceAccuracy_def]
  intro k
  rcases hFO k with ⟨hAm, hBm, hEven, hOdd⟩
  let A : Set (ℕ → Bool) :=
    {ω | IsFirstOrderAccurate (1 / 2) 1 (ceDelta R₀ k ω) ceObj (ceX R₀ k ω) (ceG R₀ k ω)}
  let As : Set (ℕ → Bool) :=
    {ω | IsSubspaceFirstOrderAccurate (1 / 2) 1 (ceDelta R₀ k ω) (ceI R₀ k ω) ceObj
      (ceX R₀ k ω) (ceG R₀ k ω)}
  have hAsm : @MeasurableSet _ (twoStageFiltration.mid k) As := by
    rw [twoStageFiltration_mid_apply]
    refine measurableSet_of_dependsOnLt (m := 2 * k + 1) fun ω₁ ω₂ h ↦ ?_
    have hk : ∀ j < 2 * k, ω₁ j = ω₂ j := fun j hj ↦ h j (by omega)
    simp only [As, Set.mem_ofPred_eq, ceDelta_dependsOnLt R₀ k ω₁ ω₂ hk,
      ceI_dependsOnLt R₀ k ω₁ ω₂ hk, ceX_dependsOnLt R₀ k ω₁ ω₂ hk,
      ceG_dependsOnLt R₀ k ω₁ ω₂ h]
  have hAm_pi : MeasurableSet A := by
    rw [twoStageFiltration_mid_apply] at hAm
    exact prefixSigma_le _ A hAm
  have hAsm_pi : MeasurableSet As := by
    rw [twoStageFiltration_mid_apply] at hAsm
    exact prefixSigma_le _ As hAsm
  have hsub : A ⊆ As := fun ω hω ↦
    isSubspaceFirstOrderAccurate_of_isFirstOrderAccurate
      (ceX_ofLp_one_and_delta R₀ k ω).2.1.le hω
  have hcond : (twoStageCoinMeasure p p)[A.indicator fun _ ↦ (1 : ℝ) |
      (twoStageFiltration.start k : MeasurableSpace (ℕ → Bool))] ≤ᵐ[twoStageCoinMeasure p p]
      (twoStageCoinMeasure p p)[As.indicator fun _ ↦ (1 : ℝ) |
      (twoStageFiltration.start k : MeasurableSpace (ℕ → Bool))] :=
    condExp_mono (Integrable.indicator (integrable_const 1) hAm_pi)
      (Integrable.indicator (integrable_const 1) hAsm_pi)
      (Eventually.of_forall (Set.indicator_le_indicator_of_subset hsub fun _ ↦ zero_le_one))
  exact ⟨hAsm, hBm, hEven.trans hcond, hOdd⟩

private lemma measureReal_compl_eq (p : unitInterval) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    (twoStageCoinMeasure p p).real Aᶜ = 1 - (twoStageCoinMeasure p p).real A := by
  rw [measureReal_def, measureReal_def, measure_compl hA (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

private lemma measureReal_coin_eq (p : unitInterval) (j : ℕ) (b : Bool) :
    (twoStageCoinMeasure p p).real {ω : ℕ → Bool | ω j = b} =
      if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b
  · have hcompl : {ω : ℕ → Bool | ω j = false} = {ω : ℕ → Bool | ω j = true}ᶜ := by
      ext ω; cases ω j <;> simp
    have hm : MeasurableSet {ω : ℕ → Bool | ω j = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply j)
    rw [hcompl, measureReal_compl_eq p hm]
    simp [measureReal_coin_true_eq]
  · simp [measureReal_coin_true_eq]

private lemma measurableSet_coin_list (l : List (ℕ × Bool)) :
    MeasurableSet[prefixSigma (l.map Prod.fst).toFinset]
      {ω : ℕ → Bool | ∀ x ∈ l, ω x.1 = x.2} := by
  refine measurableSet_of_dependsOnFinset fun ω₁ ω₂ h ↦ ?_
  simp only [Set.mem_ofPred_eq]
  refine forall₂_congr fun x hx ↦ ?_
  rw [h x.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))]

private lemma measureReal_coin_list (p : unitInterval) :
    ∀ l : List (ℕ × Bool), (l.map Prod.fst).Nodup →
      (twoStageCoinMeasure p p).real {ω : ℕ → Bool | ∀ x ∈ l, ω x.1 = x.2} =
        (l.map fun x ↦ if x.2 then (p : ℝ) else 1 - (p : ℝ)).prod := by
  intro l; induction l with
  | nil => intro _; simp [measureReal_def]
  | cons a t ih =>
    intro hnd; rw [List.map_cons, List.nodup_cons] at hnd
    have hdisj : Disjoint ({a.1} : Finset ℕ) (t.map Prod.fst).toFinset := by
      rw [Finset.disjoint_singleton_left, List.mem_toFinset]; exact hnd.1
    have hset : {ω : ℕ → Bool | ∀ x ∈ a :: t, ω x.1 = x.2} =
        {ω : ℕ → Bool | ω a.1 = a.2} ∩ {ω : ℕ → Bool | ∀ x ∈ t, ω x.1 = x.2} := by ext ω; simp
    have hma : MeasurableSet[prefixSigma ({a.1} : Finset ℕ)] {ω : ℕ → Bool | ω a.1 = a.2} :=
      measurableSet_of_dependsOnFinset fun ω₁ ω₂ h ↦ by
        simp only [Set.mem_ofPred_eq, h a.1 (Finset.mem_singleton_self a.1)]
    rw [hset, measureReal_inter_eq_mul_of_disjoint p p hdisj hma (measurableSet_coin_list t),
      measureReal_coin_eq p a.1 a.2, ih hnd.2, List.map_cons, List.prod_cons]

private def windowList (t : ℕ) : List (ℕ × Bool) :=
  [(2 * t, true), (2 * (t + 1), true), (2 * (t + 2), true), (2 * (t + 3), true),
   (2 * (t + 4), false), (2 * (t + 4) + 1, false), (2 * (t + 5), false),
   (2 * (t + 5) + 1, false), (2 * (t + 6), false), (2 * (t + 6) + 1, false)]

private lemma windowHit_eq_list (t : ℕ) :
    {ω : ℕ → Bool | windowHit t ω} = {ω : ℕ → Bool | ∀ x ∈ windowList t, ω x.1 = x.2} := by
  ext ω; simp [windowHit_iff, windowList]

private lemma measurableSet_windowHit (t : ℕ) :
    MeasurableSet[prefixSigma (Finset.Ico (2 * t) (2 * (t + 7)))]
      {ω : ℕ → Bool | windowHit t ω} := by
  rw [windowHit_eq_list]
  refine prefixSigma_mono ?_ _ (measurableSet_coin_list (windowList t))
  intro j hj; rw [List.mem_toFinset] at hj
  simp only [windowList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hj
  rw [Finset.mem_Ico]; omega

private lemma measureReal_windowHit (p : unitInterval) (t : ℕ) :
    (twoStageCoinMeasure p p).real {ω : ℕ → Bool | windowHit t ω} =
      (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 6 := by
  rw [windowHit_eq_list, measureReal_coin_list p (windowList t)]
  · simp [windowList]; ring
  · simp only [windowList, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    repeat' constructor
    all_goals first | trivial | omega

private def missWindows (base W : ℕ) : Set (ℕ → Bool) :=
  ⋂ w ∈ Finset.range W, {ω : ℕ → Bool | windowHit (base + 7 * w) ω}ᶜ

private lemma missWindows_succ (base W : ℕ) :
    missWindows base (W + 1) =
      missWindows base W ∩ {ω : ℕ → Bool | windowHit (base + 7 * W) ω}ᶜ := by
  ext ω; simp [missWindows, Finset.range_add_one, and_comm]

private lemma measurableSet_missWindows (base W : ℕ) :
    MeasurableSet[prefixSigma (Finset.Ico (2 * base) (2 * (base + 7 * W)))]
      (missWindows base W) := by
  induction W with
  | zero => simp [missWindows]
  | succ W ih =>
    rw [missWindows_succ]
    refine MeasurableSet.inter
      (prefixSigma_mono (Finset.Ico_subset_Ico_right (by omega)) _ ih)
      (MeasurableSet.compl (prefixSigma_mono (Finset.Ico_subset_Ico (by omega) (by omega)) _
        (measurableSet_windowHit (base + 7 * W))))

private lemma measureReal_missWindows (p : unitInterval) (base W : ℕ) :
    (twoStageCoinMeasure p p).real (missWindows base W) =
      (1 - (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 6) ^ W := by
  induction W with
  | zero => simp [missWindows, measureReal_def]
  | succ W ih =>
    have hdisj : Disjoint (Finset.Ico (2 * base) (2 * (base + 7 * W)))
        (Finset.Ico (2 * (base + 7 * W)) (2 * (base + 7 * W + 7))) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Ico] at hx1 hx2; omega
    have hmc : MeasurableSet[prefixSigma (Finset.Ico (2 * (base + 7 * W))
        (2 * (base + 7 * W + 7)))] {ω : ℕ → Bool | windowHit (base + 7 * W) ω}ᶜ :=
      (measurableSet_windowHit (base + 7 * W)).compl
    have hm_pi : MeasurableSet {ω : ℕ → Bool | windowHit (base + 7 * W) ω} :=
      prefixSigma_le _ _ (measurableSet_windowHit (base + 7 * W))
    rw [missWindows_succ, measureReal_inter_eq_mul_of_disjoint p p hdisj
        (measurableSet_missWindows base W) hmc, ih,
      measureReal_compl_eq p hm_pi, measureReal_windowHit]
    ring

private def missBlock (R₀ m : ℕ) : Set (ℕ → Bool) :=
  missWindows (blockStart R₀ m + 1) (blockWindows R₀ m)

private def goodEvent (R₀ : ℕ) : Set (ℕ → Bool) :=
  (⋃ m : ℕ, missBlock R₀ m)ᶜ

private lemma measurableSet_goodEvent (R₀ : ℕ) : MeasurableSet (goodEvent R₀) :=
  (MeasurableSet.iUnion fun m ↦ prefixSigma_le _ _
    (measurableSet_missWindows (blockStart R₀ m + 1) (blockWindows R₀ m))).compl

private lemma ce_goodEvent_blockStart (R₀ : ℕ) {ω : ℕ → Bool} (hω : ω ∈ goodEvent R₀) :
    ∀ m : ℕ, ceX R₀ (blockStart R₀ m) ω = 0 ∧
      ceDelta R₀ (blockStart R₀ m) ω ≤ (1 / 2 : ℝ) ^ (blockLen R₀ m + 10) := by
  intro m; induction m with
  | zero =>
    have hrun := ce_idle_run R₀ 0 ω (ceX_zero R₀ ω) (blockStart R₀ 0) fun j hj ↦
      by simpa using not_exists_blockStart_lt R₀ j hj
    simp only [Nat.zero_add] at hrun
    refine ⟨hrun.1, ?_⟩
    rw [hrun.2, ceDelta_zero, blockStart_zero]
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (blockLen R₀ 0 + 10)]
  | succ m ih =>
    have hnotmiss : ω ∉ missBlock R₀ m := fun hm ↦ hω (Set.mem_iUnion.mpr ⟨m, hm⟩)
    simp only [missBlock, missWindows, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Finset.mem_range, not_forall, Classical.not_not] at hnotmiss
    rcases hnotmiss with ⟨w, hw, hhit⟩
    have hxend := ce_window_absorbs R₀ m w ω hw ih.1 ih.2 hhit
    have hrun := ce_idle_run R₀ (blockStart R₀ m + blockLen R₀ m) ω hxend
      (blockLen R₀ (m + 1) + 10) fun j hj ↦
        not_exists_blockStart_between R₀ m (blockStart R₀ m + blockLen R₀ m + j)
          (by rw [blockLen_def]; omega) (by rw [blockStart_succ]; omega)
    rw [← blockStart_succ] at hrun
    refine ⟨hrun.1, ?_⟩
    rw [hrun.2]
    have hdle1 := (ceX_ofLp_one_and_delta R₀ (blockStart R₀ m + blockLen R₀ m) ω).2.2
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (blockLen R₀ (m + 1) + 10)]

private lemma not_tendsto_of_mem_goodEvent (R₀ : ℕ) {ω : ℕ → Bool} (hω : ω ∈ goodEvent R₀) :
    ¬ Tendsto (fun k ↦ ‖subspaceProj (ceI R₀ k ω) (gradient ceObj (ceX R₀ k ω))‖)
        atTop (𝓝 0) := by
  intro ht
  have hsub : Tendsto (fun m ↦ ‖subspaceProj (ceI R₀ (blockStart R₀ m) ω)
      (gradient ceObj (ceX R₀ (blockStart R₀ m) ω))‖) atTop (𝓝 0) :=
    ht.comp (blockStart_strictMono R₀).tendsto_atTop
  have hconst : (fun m ↦ ‖subspaceProj (ceI R₀ (blockStart R₀ m) ω)
      (gradient ceObj (ceX R₀ (blockStart R₀ m) ω))‖) = fun _ ↦ (1 / 2 : ℝ) := by
    ext m
    rw [(ce_goodEvent_blockStart R₀ hω m).1,
      ceI_eq_zero_of R₀ (blockStart R₀ m) ω (Or.inr ⟨m, rfl⟩), gradient_ceObj]
    simp [Real.cos_zero, subspaceProj_zero_vec2, norm_vec2_zero]
  rw [hconst] at hsub
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsub
  norm_num at heq

private lemma exists_R₀_goodEvent_measure_ge (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ∃ R₀ : ℕ, (1 / 2 : ℝ) ≤ (twoStageCoinMeasure p p).real (goodEvent R₀) := by
  set q : ℝ := (p : ℝ) ^ 4 * (1 - (p : ℝ)) ^ 6
  have hq0 : 0 < q := mul_pos (pow_pos hp0 4) (pow_pos (by linarith) 6)
  have hq1 : q ≤ 1 := by
    have h1 : (p : ℝ) ^ 4 ≤ 1 := pow_le_one₀ hp0.le hp1.le
    have h2 : (1 - (p : ℝ)) ^ 6 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith [pow_nonneg hp0.le 4, pow_nonneg (by linarith : 0 ≤ 1 - (p : ℝ)) 6]
  obtain ⟨R₀, hR₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith : 1 - q < 1)
  refine ⟨R₀, ?_⟩
  set μ := twoStageCoinMeasure p p
  have hUm : MeasurableSet (⋃ m : ℕ, missBlock R₀ m) :=
    MeasurableSet.iUnion fun m ↦ prefixSigma_le _ _
      (measurableSet_missWindows (blockStart R₀ m + 1) (blockWindows R₀ m))
  have hle_m : (fun m ↦ μ (missBlock R₀ m)) ≤ fun m ↦ ENNReal.ofReal ((1 / 4 : ℝ) ^ (m + 1)) := by
    intro m; dsimp only
    have hreal : μ.real (missBlock R₀ m) ≤ (1 / 4 : ℝ) ^ (m + 1) := by
      rw [missBlock, measureReal_missWindows, blockWindows_def, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (by linarith) R₀) hR₀.le (m + 1)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (missBlock R₀ m))]
    exact ENNReal.ofReal_le_ofReal hreal
  have hgeom := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  have hsum : ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) = 1 / 3 := by
    have hmul := (hgeom.mul_left (1 / 4 : ℝ)).tsum_eq
    have hrew :
        (fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 1)) = fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
      ext m; rw [pow_succ']
    rw [hrew, hmul]; norm_num
  have hsumm : Summable fun m : ℕ ↦ (1 / 4 : ℝ) ^ (m + 1) := by
    simpa [pow_succ'] using hgeom.summable.mul_left (1 / 4 : ℝ)
  have hU_le : μ (⋃ m : ℕ, missBlock R₀ m) ≤ ENNReal.ofReal (1 / 3 : ℝ) :=
    (measure_iUnion_le _).trans ((tsum_le_tsum hle_m).trans (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm, hsum]))
  have hU_real : μ.real (⋃ m : ℕ, missBlock R₀ m) ≤ 1 / 3 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_le).trans
      (by rw [ENNReal.toReal_ofReal (by norm_num)])
  rw [goodEvent, measureReal_compl_eq p hUm]; linarith

end Probability

/-- Stochastic counterexample showing that the projected-gradient convergence conclusion fails
without support stabilization: there exist a smooth bounded objective `f`, a probability parameter
`p ∈ [driftThreshold, 1)`, and an adapted `1`-sparse two-stage process satisfying all algorithmic,
smoothness, probabilistic first-order accuracy, and probabilistic subspace accuracy hypotheses
whose projected gradient norm fails to converge to `0` on a measurable event of probability at
least `1 / 2` (and hence fails almost-sure convergence). -/
theorem errata_thm3_no_support_stabilization_stochastic :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : unitInterval)
      (X G : ℕ → (ℕ → Bool) → EuclideanSpace ℝ (Fin 2))
      (Δ F0 Fs : ℕ → (ℕ → Bool) → ℝ)
      (I : ℕ → (ℕ → Bool) → Finset (Fin 2))
      (Acc : ℕ → (ℕ → Bool) → Bool),
      driftThreshold 1 (1 / 2) 2 (3 / 4) 1 0 (1 / 2) 1 ≤ (p : ℝ) ∧ (p : ℝ) < 1 ∧
      IsAdaptedSubspacePIHT 1 twoStageFiltration X G Δ F0 Fs I Acc (1 / 2) 2 1 (3 / 4) 1 ∧
      HasBoundedSmoothTrajectory 1 f X 1 ∧
      HasProbabilisticFirstOrderAccuracy (twoStageCoinMeasure p p) twoStageFiltration f
        X G Δ I F0 Fs (1 / 2) p p 0 (1 / 2) 1 ∧
      HasProbabilisticSubspaceAccuracy (twoStageCoinMeasure p p) twoStageFiltration f
        X G Δ I F0 Fs (1 / 2) p p 0 (1 / 2) 1 ∧
      (∃ E : Set (ℕ → Bool), MeasurableSet E ∧ (1 / 2 : ℝ) ≤ (twoStageCoinMeasure p p).real E ∧
        ∀ ω ∈ E, ¬ Tendsto (fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖)
          atTop (𝓝 0)) ∧
      ¬ ∀ᵐ ω ∂(twoStageCoinMeasure p p),
        Tendsto (fun k ↦ ‖subspaceProj (I k ω) (gradient f (X k ω))‖) atTop (𝓝 0) := by
  obtain ⟨θ₀, ⟨hθ0_pos, hθ0_lt⟩, hθ0_eq, _⟩ := exists_prob_thresholds
    (L := 1) (α := 1 / 2) (γ := 2) (η₁ := 3 / 4) (η₂ := 1) (εf := 0) (κf' := 1 / 2) (κg := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let p : unitInterval := ⟨θ₀, ⟨hθ0_pos.le, hθ0_lt.le⟩⟩
  obtain ⟨R₀, hgood⟩ := exists_R₀_goodEvent_measure_ge p hθ0_pos hθ0_lt
  refine ⟨ceObj, p, ceX R₀, ceG R₀, ceDelta R₀, ceF0 R₀, ceFs R₀, ceI R₀, ceAcc R₀,
    by rw [← hθ0_eq], hθ0_lt, isAdaptedSubspacePIHT_ce R₀,
    hasBoundedSmoothTrajectory_ceObj (ceX R₀),
    hasProbabilisticFirstOrderAccuracy_ce R₀ p,
    hasProbabilisticSubspaceAccuracy_ce R₀ p,
    ⟨goodEvent R₀, measurableSet_goodEvent R₀, hgood,
      fun ω hω ↦ not_tendsto_of_mem_goodEvent R₀ hω⟩, ?_⟩
  intro hae
  have hzero : twoStageCoinMeasure p p {ω | ¬ Tendsto
      (fun k ↦ ‖subspaceProj (ceI R₀ k ω) (gradient ceObj (ceX R₀ k ω))‖) atTop (𝓝 0)} = 0 :=
    ae_iff.mp hae
  have hmeas0 : twoStageCoinMeasure p p (goodEvent R₀) = 0 :=
    le_antisymm ((measure_mono fun ω hω ↦ not_tendsto_of_mem_goodEvent R₀ hω).trans hzero.le)
      zero_le
  have hreal0 : (twoStageCoinMeasure p p).real (goodEvent R₀) = 0 := by
    rw [measureReal_def, hmeas0, ENNReal.toReal_zero]
  linarith

end Papers.arxiv_2409_01413
