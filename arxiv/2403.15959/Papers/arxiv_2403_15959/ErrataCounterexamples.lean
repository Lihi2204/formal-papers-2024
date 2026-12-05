module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Hang Pham, Ariel Bachman,
   Bryan Boateng, Anirudha Majumdar, "Risk-Calibrated Human-Robot Interaction via Set-Valued
   Intent Prediction", arXiv:2403.15959 (v1), https://arxiv.org/abs/2403.15959. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15959.SingleStep
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Constructs genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 2)` robot states and actions,
`intentConfidence` softmax predictors, `predictedActionSet`, and `Measure.pi` calibration product
measures refuting the three literal typographical/omitted-hypothesis discrepancies in
`arXiv:2403.15959v1` under standard Lean axioms.

## Main declarations
- `printedMaxHBPValue`, `printedMaxHoeffdingBranch_eq_one_of_le`, `printedMaxHBPValue_of_le`,
  `printedMaxHBPValue_counterexample`
- `unstoppedCoarseGridSet`, `unstoppedCoarseGridSet_card_eq_bonferroniSet`,
  `unstoppedCoarseGrid_fails_fwer`
- `rcipHBPValue_zero_target_eq_one`, `corollary1_fails_when_target_lt_miscoverage`

## Source correspondence and errata
- `\label{eqn: HB_pval}` (`subtex/approach.tex:68`): the literal formula writes
  `\max(\hat R^j, \alpha)` inside the lower-tail Hoeffding kl-divergence branch instead of
  `\min(\hat R^j, \alpha)`. `printedMaxHoeffdingBranch_eq_one_of_le` shows that branch collapses
  to `1` whenever `\hat R^j \le \alpha`, and `printedMaxHBPValue_counterexample` refutes both
  super-uniformity and the `1 - \delta` FWER guarantee at interior empirical risk `\hat R = 3 / 4`
  and `\alpha = 1 / 8`.
- `\label{eqn: lambda_fixed_sequence}` (`subtex/approach.tex:84`): the unstopped display
  `\{\lambda^j, \theta^j : p^j \le \delta / |\mathcal{J}|\}` omits sequential stopping when
  `|\mathcal{J}| < |\Phi|`. `unstoppedCoarseGrid_fails_fwer` refutes the `1 - \delta` FWER bound
  using the repaired `rcipHBPValue` when `|\mathcal{J}| = 1 < 2 = |\Phi|`, contrasting directly
  with `gridFixedSequenceSet` on the identical scenario distribution.
- Corollary (`subtex/approach.tex:299-301`): calibrating secondary risks at
  `\alpha_k = \max(\alpha_k' - \alpha_1, 0)` without `\alpha_1 \le \alpha_k'` fails when
  `\alpha_k' < \alpha_1`. `corollary1_fails_when_target_lt_miscoverage` exhibits a singleton-only
  action predictor with `miscoverageRisk = 3 / 8 \le 1 / 2 = \alpha_1` and `helpRisk = 0 = \alpha_2`
  whose union risk is `3 / 8 > 1 / 4 = \alpha_2'`, while `rcipHBPValue_zero_target_eq_one` shows
  calibration at target `0` yields `p`-value `1` identically. See `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2403_15959
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### Shared Planar Carrier Helpers -/

private noncomputable def weightedDirac {Ω ι : Type*} [MeasurableSpace Ω]
    (w : ι → ℝ) (s : ι → Ω) : Measure Ω :=
  Measure.sum fun i : ι ↦ ENNReal.ofReal (w i) • Measure.dirac (s i)

private lemma isProbabilityMeasure_weightedDirac {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : ι, w i = 1) (s : ι → Ω) :
    IsProbabilityMeasure (weightedDirac w s) := by
  refine ⟨?_⟩
  rw [weightedDirac, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hsum, ENNReal.ofReal_one]

private lemma weightedDirac_real_apply {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (s : ι → Ω) {E : Set Ω} (hE : MeasurableSet E) :
    (weightedDirac w s).real E = ∑ i : ι, E.indicator (fun _ ↦ w i) (s i) := by
  have hterm : ∀ i : ι, 0 ≤ E.indicator (fun _ ↦ w i) (s i) := fun i ↦
    Set.indicator_nonneg (fun _ _ ↦ hw i) _
  have hval : weightedDirac w s E =
      ENNReal.ofReal (∑ i : ι, E.indicator (fun _ ↦ w i) (s i)) := by
    rw [weightedDirac, Measure.sum_apply _ hE, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun i _ ↦ hterm i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, Measure.dirac_apply' _ hE, smul_eq_mul]
    by_cases hi : s i ∈ E <;> simp [hi]
  rw [Measure.real_def, hval, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ hterm i)]

private lemma measureReal_pi_univ_pi {Ω : Type*} [MeasurableSpace Ω] (D : Measure Ω)
    [IsProbabilityMeasure D] {M : ℕ} (f : Fin M → Set Ω) :
    (Measure.pi fun _ : Fin M ↦ D).real (Set.univ.pi f) = ∏ i : Fin M, D.real (f i) := by
  rw [Measure.real_def, Measure.pi_pi, ENNReal.toReal_prod]; rfl

private noncomputable def planarIntentAction (z : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  if z = 0 then !₂[1, 0] else !₂[0, 1]

private lemma planarIntentAction_injective : Function.Injective planarIntentAction := by
  intro z₁ z₂ h
  fin_cases z₁ <;> fin_cases z₂
  · rfl
  · exfalso; have h0 := congrArg (· 0) h; norm_num [planarIntentAction] at h0
  · exfalso; have h0 := congrArg (· 0) h; norm_num [planarIntentAction] at h0
  · rfl

private lemma aggScore_planar_eq {Θ Ctx : Type*} (G : Θ → Ctx → Fin 2 → ℝ) (θ : Θ) (x : Ctx)
    (h1 : G θ x 1 = 0) (z : Fin 2) :
    aggregatedActionScore (intentConfidence G) planarIntentAction θ x z =
      if z = 0 then Real.exp (G θ x 0) / (Real.exp (G θ x 0) + 1)
      else 1 / (Real.exp (G θ x 0) + 1) := by
  rw [aggregatedActionScore_eq_of_injective (intentConfidence G) planarIntentAction_injective,
    intentConfidence_eq_div, Fin.sum_univ_two, h1, Real.exp_zero]
  fin_cases z <;> simp [h1]

private lemma aggScore_planar_pos_log2 {Θ Ctx : Type*} (G : Θ → Ctx → Fin 2 → ℝ) (θ : Θ)
    (x : Ctx) (h0 : G θ x 0 = Real.log 2) (h1 : G θ x 1 = 0) :
    aggregatedActionScore (intentConfidence G) planarIntentAction θ x 0 = 2 / 3 ∧
      aggregatedActionScore (intentConfidence G) planarIntentAction θ x 1 = 1 / 3 := by
  have hexp : Real.exp (G θ x 0) = 2 := by rw [h0]; exact Real.exp_log (by norm_num)
  rw [aggScore_planar_eq G θ x h1 0, aggScore_planar_eq G θ x h1 1, hexp]; norm_num

private lemma aggScore_planar_neg_log2 {Θ Ctx : Type*} (G : Θ → Ctx → Fin 2 → ℝ) (θ : Θ)
    (x : Ctx) (h0 : G θ x 0 = -Real.log 2) (h1 : G θ x 1 = 0) :
    aggregatedActionScore (intentConfidence G) planarIntentAction θ x 0 = 1 / 3 ∧
      aggregatedActionScore (intentConfidence G) planarIntentAction θ x 1 = 2 / 3 := by
  have hexp : Real.exp (G θ x 0) = 1 / 2 := by
    rw [h0, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [aggScore_planar_eq G θ x h1 0, aggScore_planar_eq G θ x h1 1, hexp]; norm_num

/-! ### Discrepancy 1: `max` vs `min` in the Hoeffding–Bentkus `p`-Value -/

/-- Literal printed Hoeffding–Bentkus `p`-value placing `max rHat (α : ℝ)` instead of
`min rHat (α : ℝ)` inside the lower-tail kl-divergence branch. -/
noncomputable def printedMaxHBPValue (rHat : ℝ) (α : unitInterval) (M : ℕ) : ℝ :=
  min (Real.exp (-(M : ℝ) * InformationTheory.binaryKLDiv (max rHat (α : ℝ)) (α : ℝ)))
    (ProbabilityTheory.bentkusPValue rHat α M)

lemma printedMaxHBPValue_def (rHat : ℝ) (α : unitInterval) (M : ℕ) :
    printedMaxHBPValue rHat α M =
      min (Real.exp (-(M : ℝ) * InformationTheory.binaryKLDiv (max rHat (α : ℝ)) (α : ℝ)))
        (ProbabilityTheory.bentkusPValue rHat α M) := by rfl

/-- Whenever `rHat ≤ (α : ℝ)`, the `max`-branch kl-divergence factor collapses identically
to `1`. -/
theorem printedMaxHoeffdingBranch_eq_one_of_le {rHat : ℝ} {α : unitInterval}
    (h : rHat ≤ (α : ℝ)) (M : ℕ) :
    Real.exp (-(M : ℝ) * InformationTheory.binaryKLDiv (max rHat (α : ℝ)) (α : ℝ)) = 1 := by
  rw [max_eq_right h, InformationTheory.binaryKLDiv_self, mul_zero, Real.exp_zero]

/-- Whenever `rHat ≤ (α : ℝ)`, `printedMaxHBPValue` loses its Hoeffding term and reduces to
`min 1 (bentkusPValue rHat α M)`. -/
theorem printedMaxHBPValue_of_le {rHat : ℝ} {α : unitInterval} (h : rHat ≤ (α : ℝ)) (M : ℕ) :
    printedMaxHBPValue rHat α M = min 1 (ProbabilityTheory.bentkusPValue rHat α M) := by
  rw [printedMaxHBPValue_def, printedMaxHoeffdingBranch_eq_one_of_le h]

private lemma exp_neg_four_mul_binaryKLDiv_three_fourths_one_eighth :
    Real.exp (-(4 : ℝ) * InformationTheory.binaryKLDiv (3 / 4) (1 / 8)) = 7 / 432 := by
  have hkl : -(4 : ℝ) * InformationTheory.binaryKLDiv (3 / 4) (1 / 8) =
      -(3 * Real.log 6 + Real.log (2 / 7)) := by
    rw [InformationTheory.binaryKLDiv_def]
    have h6 : (3 : ℝ) / 4 / (1 / 8) = 6 := by norm_num
    have h27 : (1 - (3 : ℝ) / 4) / (1 - 1 / 8) = 2 / 7 := by norm_num
    rw [h6, h27]; ring
  have hlog : 3 * Real.log 6 + Real.log (2 / 7) = Real.log (432 / 7) := by
    have hpow : (3 : ℝ) * Real.log 6 = Real.log ((6 : ℝ) ^ 3) := by rw [Real.log_pow]; norm_num
    rw [hpow, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [hkl, hlog, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

private noncomputable def maxHBLogits (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (z : Fin 2) : ℝ :=
  if z = 0 then θ * x 0 else 0

private lemma measurable_maxHBLogits (θ : ℝ) (z : Fin 2) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ maxHBLogits θ x z) := by
  fin_cases z
  · simp only [maxHBLogits]
    exact measurable_const.mul (EuclideanSpace.proj 0).continuous.measurable
  · simp [maxHBLogits]

/-- Genuine-carrier counterexample refuting null super-uniformity and single-step FWER control for
`printedMaxHBPValue` at interior empirical risk `3 / 4 ∈ (0, 1)` and `α = 1 / 8 ∈ (0, 1)`. -/
theorem printedMaxHBPValue_counterexample :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2))
      (G : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (uStar : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (branch : Unit → List (ℝ × ℝ)) (α : unitInterval),
      IsProbabilityMeasure D ∧ Function.Injective uStar ∧
      (∀ θ z, Measurable (fun xBar ↦ intentConfidence G θ xBar z)) ∧
      (α : ℝ) = 1 / 8 ∧
      let g := intentConfidence G
      let P := predictedActionSet g uStar (1 / 2) (Real.log 2)
      let loss := miscoverageLoss uStar P
      miscoverageRisk D uStar P = 3 / 4 ∧
      1 / 4 < (Measure.pi fun _ : Fin 4 ↦ D).real
        {cal | empiricalRisk loss cal = 3 / 4 ∧
          printedMaxHBPValue (empiricalRisk loss cal) α 4 ≤ 1 / 4} ∧
      1 / 4 < (Measure.pi fun _ : Fin 4 ↦ D).real
        {cal | printedMaxHBPValue (empiricalRisk loss cal) α 4 ≤ 1 / 4} ∧
      (Measure.pi fun _ : Fin 4 ↦ D).real
        {cal | ∀ φ ∈ fixedSequenceSet ({()} : Finset Unit) branch
          (fun ψ : ℝ × ℝ ↦ printedMaxHBPValue
            (empiricalRisk (miscoverageLoss uStar (predictedActionSet g uStar ψ.1 ψ.2)) cal)
            α 4) (1 / 4),
          miscoverageRisk D uStar (predictedActionSet g uStar φ.1 φ.2) ≤ (α : ℝ)} <
        1 - 1 / 4 := by
  classical
  let s : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin 2 :=
    fun i ↦ if i = 0 then (!₂[-1, 0], 0) else (!₂[1, 0], 0)
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 4 else 1 / 4
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hsum : ∑ i : Fin 2, w i = 1 := by simp [Fin.sum_univ_two, w]; norm_num
  let D := weightedDirac w s
  have hProb : IsProbabilityMeasure D := isProbabilityMeasure_weightedDirac hw hsum s
  let α : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let branch : Unit → List (ℝ × ℝ) := fun _ ↦ [(1 / 2, Real.log 2)]
  have hg : ∀ θ z, Measurable (fun xBar ↦ intentConfidence maxHBLogits θ xBar z) :=
    fun θ z ↦ measurable_intentConfidence (measurable_maxHBLogits θ) z
  let g := intentConfidence maxHBLogits
  let P := predictedActionSet g planarIntentAction (1 / 2) (Real.log 2)
  let E := miscoverageEvent planarIntentAction P
  let loss := miscoverageLoss planarIntentAction P
  have hMeasE : MeasurableSet E :=
    measurableSet_miscoverageEvent_predictedActionSet planarIntentAction (1 / 2) (hg (Real.log 2))
  have hs0E : s 0 ∈ E := by
    rw [mem_miscoverageEvent_iff, uStar_mem_predictedActionSet_iff]
    change ¬ 1 / 2 ≤ aggregatedActionScore g planarIntentAction (Real.log 2) !₂[-1, 0] 0
    rw [(aggScore_planar_neg_log2 maxHBLogits (Real.log 2) !₂[-1, 0]
      (by simp [maxHBLogits]) (by simp [maxHBLogits])).1]; norm_num
  have hs1E : s 1 ∉ E := by
    rw [mem_miscoverageEvent_iff, not_not, uStar_mem_predictedActionSet_iff]
    change 1 / 2 ≤ aggregatedActionScore g planarIntentAction (Real.log 2) !₂[1, 0] 0
    rw [(aggScore_planar_pos_log2 maxHBLogits (Real.log 2) !₂[1, 0]
      (by simp [maxHBLogits]) (by simp [maxHBLogits])).1]; norm_num
  have hDE : D.real E = 3 / 4 := by
    rw [weightedDirac_real_apply hw s hMeasE, Fin.sum_univ_two]
    simp [hs0E, hs1E, w]
  have hDEc : D.real Eᶜ = 1 / 4 := by rw [probReal_compl_eq_one_sub hMeasE, hDE]; norm_num
  have hPval : printedMaxHBPValue (3 / 4) α 4 ≤ 1 / 4 := by
    rw [printedMaxHBPValue_def]
    refine (min_le_left _ _).trans ?_
    rw [max_eq_left (by norm_num [α] : (α : ℝ) ≤ 3 / 4), show (α : ℝ) = 1 / 8 from rfl,
      Nat.cast_ofNat, exp_neg_four_mul_binaryKLDiv_three_fourths_one_eighth]; norm_num
  let μ := Measure.pi fun _ : Fin 4 ↦ D
  let C : Fin 4 → Set (Fin 4 → EuclideanSpace ℝ (Fin 2) × Fin 2) :=
    fun k ↦ Set.univ.pi fun i : Fin 4 ↦ if i = k then Eᶜ else E
  have hMeasC : ∀ k : Fin 4, MeasurableSet (C k) := fun k ↦
    MeasurableSet.univ_pi fun i ↦ by split_ifs; exacts [hMeasE.compl, hMeasE]
  have hDisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) C :=
    fun j _ k _ hjk ↦ Set.disjoint_left.mpr fun cal hj hk ↦
      (by simpa [C] using hj j trivial : cal j ∉ E)
        (by simpa [C, hjk] using hk j trivial : cal j ∈ E)
  have hμC : ∀ k : Fin 4, μ.real (C k) = 27 / 256 := fun k ↦ by
    rw [measureReal_pi_univ_pi D]
    fin_cases k <;> simp [Fin.prod_univ_four, hDE, hDEc] <;> norm_num
  let U := ⋃ k ∈ (Finset.univ : Finset (Fin 4)), C k
  have hMeasU : MeasurableSet U := Finset.univ.measurableSet_biUnion fun k _ ↦ hMeasC k
  have hμU : μ.real U = 27 / 64 := by
    rw [measureReal_biUnion_finset hDisj fun k _ ↦ hMeasC k]; simp [hμC]; norm_num
  have hEmpC : ∀ k : Fin 4, ∀ cal ∈ C k, empiricalRisk loss cal = 3 / 4 := fun k cal hcal ↦ by
    have hterm : ∀ i : Fin 4, loss (cal i) = if i = k then 0 else 1 := fun i ↦ by
      have hi := hcal i trivial
      dsimp only [loss]
      rw [miscoverageLoss_def]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, Set.mem_compl_iff] at hi ⊢
        exact Set.indicator_of_notMem hi _
      · simp only [hik, ↓reduceIte] at hi ⊢
        exact Set.indicator_of_mem hi _
    rw [empiricalRisk_def]; simp_rw [hterm]
    fin_cases k <;> simp [Fin.sum_univ_four] <;> norm_num
  have hSubInt : U ⊆ {cal | empiricalRisk loss cal = 3 / 4 ∧
      printedMaxHBPValue (empiricalRisk loss cal) α 4 ≤ 1 / 4} := by
    rintro cal hcal
    obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hcal
    exact ⟨hEmpC k cal hk, (hEmpC k cal hk) ▸ hPval⟩
  have hIntGt : (1 : ℝ) / 4 < μ.real {cal | empiricalRisk loss cal = 3 / 4 ∧
      printedMaxHBPValue (empiricalRisk loss cal) α 4 ≤ 1 / 4} :=
    (by norm_num [hμU] : (1 : ℝ) / 4 < μ.real U).trans_le (measureReal_mono hSubInt)
  have hPvalGt : (1 : ℝ) / 4 < μ.real {cal |
      printedMaxHBPValue (empiricalRisk loss cal) α 4 ≤ 1 / 4} :=
    hIntGt.trans_le (measureReal_mono fun _ h ↦ h.2)
  have hFWERLt : μ.real {cal | ∀ φ ∈ fixedSequenceSet ({()} : Finset Unit) branch
      (fun ψ : ℝ × ℝ ↦ printedMaxHBPValue
        (empiricalRisk (miscoverageLoss planarIntentAction
          (predictedActionSet g planarIntentAction ψ.1 ψ.2)) cal) α 4) (1 / 4),
      miscoverageRisk D planarIntentAction
        (predictedActionSet g planarIntentAction φ.1 φ.2) ≤ (α : ℝ)} < 1 - 1 / 4 := by
    have hSubCompl : {cal | ∀ φ ∈ fixedSequenceSet ({()} : Finset Unit) branch
        (fun ψ : ℝ × ℝ ↦ printedMaxHBPValue
          (empiricalRisk (miscoverageLoss planarIntentAction
            (predictedActionSet g planarIntentAction ψ.1 ψ.2)) cal) α 4) (1 / 4),
        miscoverageRisk D planarIntentAction
          (predictedActionSet g planarIntentAction φ.1 φ.2) ≤ (α : ℝ)} ⊆ Uᶜ := by
      intro cal hcal hU
      obtain ⟨_, hpv⟩ := hSubInt hU
      have hmem : ((1 / 2 : ℝ), Real.log 2) ∈ fixedSequenceSet ({()} : Finset Unit) branch
          (fun ψ : ℝ × ℝ ↦ printedMaxHBPValue
            (empiricalRisk (miscoverageLoss planarIntentAction
              (predictedActionSet g planarIntentAction ψ.1 ψ.2)) cal) α 4) (1 / 4) := by
        refine mem_fixedSequenceSet_iff.mpr ⟨(), Finset.mem_singleton_self (),
          ⟨0, Nat.zero_lt_one⟩, rfl, fun m _ ↦ ?_⟩
        rw [Fin.eq_zero m, Finset.card_singleton, Nat.cast_one, div_one]; exact hpv
      have hle := hcal _ hmem
      rw [miscoverageRisk_def, hDE, show (α : ℝ) = 1 / 8 from rfl] at hle; norm_num at hle
    refine (measureReal_mono hSubCompl).trans_lt ?_
    rw [probReal_compl_eq_one_sub hMeasU, hμU]; norm_num
  exact ⟨D, maxHBLogits, planarIntentAction, branch, α, hProb, planarIntentAction_injective, hg,
    rfl, by rw [miscoverageRisk_def, hDE], hIntGt, hPvalGt, hFWERLt⟩

/-! ### Discrepancy 2: Unstopped Coarse-Grid Thresholding When `|J| < |Φ|` -/

/-- Literal unstopped coarse-grid threshold set `{φ ∈ Φs | pVal φ ≤ δ / Jcard}` omitting
sequential first-failure stopping along each grid branch. -/
def unstoppedCoarseGridSet {Φ : Type*} (Φs : Finset Φ) (Jcard : ℕ) (pVal : Φ → ℝ)
    (δ : ℝ) : Set Φ :=
  {φ ∈ (Φs : Set Φ) | pVal φ ≤ δ / (Jcard : ℝ)}

lemma unstoppedCoarseGridSet_def {Φ : Type*} (Φs : Finset Φ) (Jcard : ℕ) (pVal : Φ → ℝ)
    (δ : ℝ) :
    unstoppedCoarseGridSet Φs Jcard pVal δ =
      {φ ∈ (Φs : Set Φ) | pVal φ ≤ δ / (Jcard : ℝ)} := by rfl

@[simp] lemma mem_unstoppedCoarseGridSet_iff {Φ : Type*} {Φs : Finset Φ} {Jcard : ℕ}
    {pVal : Φ → ℝ} {δ : ℝ} {φ : Φ} :
    φ ∈ unstoppedCoarseGridSet Φs Jcard pVal δ ↔
      φ ∈ Φs ∧ pVal φ ≤ δ / (Jcard : ℝ) := by rfl

/-- When `Jcard = Φs.card`, `unstoppedCoarseGridSet` coincides with `bonferroniSet`. -/
theorem unstoppedCoarseGridSet_card_eq_bonferroniSet {Φ : Type*} (Φs : Finset Φ)
    (pVal : Φ → ℝ) (δ : ℝ) :
    unstoppedCoarseGridSet Φs Φs.card pVal δ = bonferroniSet Φs pVal δ := by
  rw [unstoppedCoarseGridSet_def, bonferroniSet_def]

private noncomputable def twoCoordLogits (θ : Fin 2) (x : EuclideanSpace ℝ (Fin 2))
    (z : Fin 2) : ℝ :=
  if z = 0 then Real.log 2 * x θ else 0

private lemma measurable_twoCoordLogits (θ : Fin 2) (z : Fin 2) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ twoCoordLogits θ x z) := by
  fin_cases z
  · simp only [twoCoordLogits]
    exact measurable_const.mul (EuclideanSpace.proj θ).continuous.measurable
  · simp [twoCoordLogits]

/-- Genuine-carrier counterexample showing that when `J.card < Φs.card` (`1 < 2`), the unstopped
set `unstoppedCoarseGridSet` using the repaired `rcipHBPValue` violates `1 - δ` FWER control,
whereas `gridFixedSequenceSet` controls FWER at level `1 - δ` on the identical instance. -/
theorem unstoppedCoarseGrid_fails_fwer :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2))
      (G : Fin 2 → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (uStar : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (φGrid : Fin 2 → ℝ × Fin 2) (J : Finset (Fin 2)) (α : unitInterval),
      IsProbabilityMeasure D ∧ Function.Injective uStar ∧ Function.Injective φGrid ∧
      (∀ θ z, Measurable (fun xBar ↦ intentConfidence G θ xBar z)) ∧
      J.Nonempty ∧ J.card < (Finset.univ.image φGrid).card ∧ (α : ℝ) = 1 / 2 ∧
      let g := intentConfidence G
      let Φs := Finset.univ.image φGrid
      let pVal := fun (cal : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin 2) (φ : ℝ × Fin 2) ↦
        rcipHBPValue (miscoverageLoss uStar (predictedActionSet g uStar φ.1 φ.2)) α cal
      (∀ k : Fin 2, miscoverageRisk D uStar
        (predictedActionSet g uStar (φGrid k).1 (φGrid k).2) = 17 / 32) ∧
      (Measure.pi fun _ : Fin 2 ↦ D).real
        {cal | ∀ φ ∈ unstoppedCoarseGridSet Φs J.card (pVal cal) (1 / 4),
          miscoverageRisk D uStar (predictedActionSet g uStar φ.1 φ.2) ≤ (α : ℝ)} <
        1 - 1 / 4 ∧
      1 - 1 / 4 ≤ (Measure.pi fun _ : Fin 2 ↦ D).real
        {cal | ∀ φ ∈ gridFixedSequenceSet φGrid J (pVal cal) (1 / 4),
          miscoverageRisk D uStar (predictedActionSet g uStar φ.1 φ.2) ≤ (α : ℝ)} := by
  classical
  let s : Fin 4 → EuclideanSpace ℝ (Fin 2) × Fin 2
    | 0 => (!₂[-1, -1], 0)
    | 1 => (!₂[-1, 1], 0)
    | 2 => (!₂[1, -1], 0)
    | 3 => (!₂[1, 1], 0)
  let w : Fin 4 → ℝ
    | 0 => 289 / 1024
    | 1 => 255 / 1024
    | 2 => 255 / 1024
    | 3 => 225 / 1024
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hsum : ∑ i : Fin 4, w i = 1 := by simp [Fin.sum_univ_four, w]; norm_num
  let D := weightedDirac w s
  have hProb : IsProbabilityMeasure D := isProbabilityMeasure_weightedDirac hw hsum s
  let φGrid : Fin 2 → ℝ × Fin 2 := fun k ↦ (1 / 2, k)
  have hφInj : Function.Injective φGrid := fun _ _ h ↦ (Prod.mk.inj h).2
  let J : Finset (Fin 2) := {0}
  let α : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hg : ∀ θ z, Measurable (fun xBar ↦ intentConfidence twoCoordLogits θ xBar z) :=
    fun θ z ↦ measurable_intentConfidence (measurable_twoCoordLogits θ) z
  let g := intentConfidence twoCoordLogits
  let P : Fin 2 → EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ predictedActionSet g planarIntentAction (1 / 2) k
  let E : Fin 2 → Set (EuclideanSpace ℝ (Fin 2) × Fin 2) :=
    fun k ↦ miscoverageEvent planarIntentAction (P k)
  have hMeasE : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_miscoverageEvent_predictedActionSet planarIntentAction (1 / 2) (hg k)
  have hsE0 : s 0 ∈ E 0 ∧ s 1 ∈ E 0 ∧ s 2 ∉ E 0 ∧ s 3 ∉ E 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_miscoverageEvent_iff, uStar_mem_predictedActionSet_iff,
        (aggScore_planar_neg_log2 twoCoordLogits 0 !₂[-1, -1]
          (by simp [twoCoordLogits]) (by simp [twoCoordLogits])).1]; norm_num
    · rw [mem_miscoverageEvent_iff, uStar_mem_predictedActionSet_iff,
        (aggScore_planar_neg_log2 twoCoordLogits 0 !₂[-1, 1]
          (by simp [twoCoordLogits]) (by simp [twoCoordLogits])).1]; norm_num
    · rw [mem_miscoverageEvent_iff, not_not, uStar_mem_predictedActionSet_iff,
        (aggScore_planar_pos_log2 twoCoordLogits 0 !₂[1, -1]
          (by simp [twoCoordLogits]) (by simp [twoCoordLogits])).1]; norm_num
    · rw [mem_miscoverageEvent_iff, not_not, uStar_mem_predictedActionSet_iff,
        (aggScore_planar_pos_log2 twoCoordLogits 0 !₂[1, 1]
          (by simp [twoCoordLogits]) (by simp [twoCoordLogits])).1]; norm_num
  have hsE1 : s 0 ∈ E 1 ∧ s 1 ∉ E 1 ∧ s 2 ∈ E 1 ∧ s 3 ∉ E 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mem_miscoverageEvent_iff, uStar_mem_predictedActionSet_iff,
        (aggScore_planar_neg_log2 twoCoordLogits 1 !₂[-1, -1]
          (by simp [twoCoordLogits]) (by simp [twoCoordLogits])).1]; norm_num
    · rw [mem_miscoverageEvent_iff, not_not, uStar_mem_predictedActionSet_iff,
        (aggScore_planar_pos_log2 twoCoordLogits 1 !₂[-1, 1]
          (by simp [twoCoordLogits]) (by simp [twoCoordLogits])).1]; norm_num
    · rw [mem_miscoverageEvent_iff, uStar_mem_predictedActionSet_iff,
        (aggScore_planar_neg_log2 twoCoordLogits 1 !₂[1, -1]
          (by simp [twoCoordLogits]) (by simp [twoCoordLogits])).1]; norm_num
    · rw [mem_miscoverageEvent_iff, not_not, uStar_mem_predictedActionSet_iff,
        (aggScore_planar_pos_log2 twoCoordLogits 1 !₂[1, 1]
          (by simp [twoCoordLogits]) (by simp [twoCoordLogits])).1]; norm_num
  have hDE : ∀ k : Fin 2, D.real (E k) = 17 / 32 := fun k ↦ by
    rw [weightedDirac_real_apply hw s (hMeasE k), Fin.sum_univ_four]
    fin_cases k
    · dsimp only; rw [Fin.zero_eta, Set.indicator_of_mem hsE0.1, Set.indicator_of_mem hsE0.2.1,
        Set.indicator_of_notMem hsE0.2.2.1, Set.indicator_of_notMem hsE0.2.2.2]; norm_num [w]
    · dsimp only; rw [Fin.mk_one, Set.indicator_of_mem hsE1.1, Set.indicator_of_notMem hsE1.2.1,
        Set.indicator_of_mem hsE1.2.2.1, Set.indicator_of_notMem hsE1.2.2.2]; norm_num [w]
  have hDEc : ∀ k : Fin 2, D.real (E k)ᶜ = 15 / 32 := fun k ↦ by
    rw [probReal_compl_eq_one_sub (hMeasE k), hDE k]; norm_num
  have hDInter : D.real ((E 0)ᶜ ∩ (E 1)ᶜ) = 225 / 1024 := by
    rw [weightedDirac_real_apply hw s ((hMeasE 0).compl.inter (hMeasE 1).compl), Fin.sum_univ_four,
      Set.indicator_of_notMem (by simp [hsE0.1]), Set.indicator_of_notMem (by simp [hsE0.2.1]),
      Set.indicator_of_notMem (by simp [hsE1.2.2.1]),
      Set.indicator_of_mem (show s 3 ∈ (E 0)ᶜ ∩ (E 1)ᶜ from ⟨hsE0.2.2.2, hsE1.2.2.2⟩)]
    norm_num [w]
  let μ := Measure.pi fun _ : Fin 2 ↦ D
  let A : Fin 2 → Set (Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin 2) :=
    fun k ↦ Set.univ.pi fun _ : Fin 2 ↦ (E k)ᶜ
  have hMeasA : ∀ k, MeasurableSet (A k) := fun k ↦
    MeasurableSet.univ_pi fun _ ↦ (hMeasE k).compl
  have hμA : ∀ k : Fin 2, μ.real (A k) = 225 / 1024 := fun k ↦ by
    rw [measureReal_pi_univ_pi D, Fin.prod_univ_two, hDEc k]; norm_num
  have hAInter : A 0 ∩ A 1 = Set.univ.pi fun _ : Fin 2 ↦ (E 0)ᶜ ∩ (E 1)ᶜ := by
    ext cal; simp [A, forall_and]
  have hμInter : μ.real (A 0 ∩ A 1) = 50625 / 1048576 := by
    rw [hAInter, measureReal_pi_univ_pi D, Fin.prod_univ_two, hDInter]; norm_num
  have hμUnion : μ.real (A 0 ∪ A 1) = 410175 / 1048576 := by
    have hadd := measureReal_union_add_inter (μ := μ) (s := A 0) (hMeasA 1)
    rw [hμA 0, hμA 1, hμInter] at hadd; linarith
  let Φs := Finset.univ.image φGrid
  let pVal := fun (cal : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin 2) (φ : ℝ × Fin 2) ↦
    rcipHBPValue (miscoverageLoss planarIntentAction
      (predictedActionSet g planarIntentAction φ.1 φ.2)) α cal
  have hUnstoppedLt : μ.real {cal | ∀ φ ∈ unstoppedCoarseGridSet Φs J.card (pVal cal) (1 / 4),
      miscoverageRisk D planarIntentAction
        (predictedActionSet g planarIntentAction φ.1 φ.2) ≤ (α : ℝ)} < 1 - 1 / 4 := by
    have hSub : {cal | ∀ φ ∈ unstoppedCoarseGridSet Φs J.card (pVal cal) (1 / 4),
        miscoverageRisk D planarIntentAction
          (predictedActionSet g planarIntentAction φ.1 φ.2) ≤ (α : ℝ)} ⊆ (A 0 ∪ A 1)ᶜ := by
      intro cal hcal hU
      have hBranch : ∀ k : Fin 2, cal ∈ A k → False := fun k hk ↦ by
        have hemp : empiricalRisk (miscoverageLoss planarIntentAction (P k)) cal = 0 := by
          rw [empiricalRisk_def, Fin.sum_univ_two, miscoverageLoss_def, miscoverageLoss_def,
            Set.indicator_of_notMem (hk 0 trivial), Set.indicator_of_notMem (hk 1 trivial)]
          norm_num
        have hpv : pVal cal (φGrid k) ≤ (1 / 4 : ℝ) / (J.card : ℝ) := by
          change rcipHBPValue (miscoverageLoss planarIntentAction (P k)) α cal ≤ _
          rw [rcipHBPValue_eq_zero_eval α hemp, show J.card = 1 from rfl]; norm_num [α]
        have hmem : φGrid k ∈ unstoppedCoarseGridSet Φs J.card (pVal cal) (1 / 4) :=
          mem_unstoppedCoarseGridSet_iff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), hpv⟩
        have hle := hcal (φGrid k) hmem
        rw [miscoverageRisk_def, show predictedActionSet g planarIntentAction (φGrid k).1
          (φGrid k).2 = P k from rfl, hDE k, show (α : ℝ) = 1 / 2 from rfl] at hle
        norm_num at hle
      rcases hU with h0 | h1; exacts [hBranch 0 h0, hBranch 1 h1]
    refine (measureReal_mono hSub).trans_lt ?_
    rw [probReal_compl_eq_one_sub ((hMeasA 0).union (hMeasA 1)), hμUnion]; norm_num
  have hStoppedGe : 1 - 1 / 4 ≤ μ.real
      {cal | ∀ φ ∈ gridFixedSequenceSet φGrid J (pVal cal) (1 / 4),
        miscoverageRisk D planarIntentAction
          (predictedActionSet g planarIntentAction φ.1 φ.2) ≤ (α : ℝ)} :=
    (singleStep_singleRisk_grid_control D planarIntentAction hg (by decide : 0 < 2) φGrid J α
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans (measureReal_mono fun _ hcal φ hφ ↦ (hcal φ hφ).1)
  have hCardLt : J.card < Φs.card := by
    rw [show J.card = 1 from rfl, Finset.card_image_of_injective _ hφInj, Finset.card_univ,
      Fintype.card_fin]; decide
  exact ⟨D, twoCoordLogits, planarIntentAction, φGrid, J, α, hProb, planarIntentAction_injective,
    hφInj, hg, Finset.singleton_nonempty 0, hCardLt, rfl,
    fun k ↦ by rw [miscoverageRisk_def]; exact hDE k, hUnstoppedLt, hStoppedGe⟩

/-! ### Discrepancy 3: Shift-Adjusted Nominal Target `max(α_k' - α_1, 0)` When `α_k' < α_1` -/

/-- At risk target `0 : unitInterval`, `rcipHBPValue` is identically `1` for every nonnegative
loss and sample size `M`, so Hoeffding–Bentkus calibration never rejects at level `δ < 1`. -/
theorem rcipHBPValue_zero_target_eq_one {Sample : Type*} {M : ℕ} {loss : Sample → ℝ}
    (hNonneg : ∀ s, 0 ≤ loss s) (cal : Fin M → Sample) :
    rcipHBPValue loss (0 : unitInterval) cal = 1 := by
  have hr : 0 ≤ empiricalRisk loss cal := empiricalRisk_nonneg hNonneg cal
  rw [rcipHBPValue_def]
  refine le_antisymm ?_ ?_
  · rw [hoeffdingBentkusPValue_def]
    exact (min_le_left _ _).trans_eq (hoeffdingKLPValue_of_le (by simpa using hr) M)
  · have hmono := monotoneOn_hoeffdingBentkusPValue (α := (0 : unitInterval))
      (by norm_num) M (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr hr
    simpa [hoeffdingBentkusPValue_zero_left] using hmono

private noncomputable def signSplitLogits (_θ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (z : Fin 2) : ℝ :=
  if z = 0 then
    ({y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0}.indicator (fun _ ↦ 2 * Real.log 2) x - Real.log 2)
  else 0

private lemma measurable_signSplitLogits (θ : ℝ) (z : Fin 2) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ signSplitLogits θ x z) := by
  fin_cases z
  · simp only [signSplitLogits]
    exact (measurable_const.indicator
      (measurableSet_le measurable_const (EuclideanSpace.proj 0).continuous.measurable)).sub
      measurable_const
  · simp [signSplitLogits]

/-- Genuine-carrier counterexample showing that when `(α₂' : ℝ) < (α₁ : ℝ)` (`1 / 4 < 1 / 2`),
setting `α₂ = max(α₂' - α₁, 0) = 0` fails to bound the shift-inclusive union risk by `α₂'` even
when `predictedActionSet` is everywhere a singleton (`helpRisk = 0 ≤ α₂` and
`miscoverageRisk = 3 / 8 ≤ α₁`), while calibration at `α₂ = 0` never rejects for any `δ < 1`. -/
theorem corollary1_fails_when_target_lt_miscoverage {ι : Type*} :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 2) × Fin 2))
      (G : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (uStar : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (α₁ α₂' α₂ : unitInterval),
      IsProbabilityMeasure D ∧ Function.Injective uStar ∧
      (∀ θ z, Measurable (fun xBar ↦ intentConfidence G θ xBar z)) ∧
      (α₁ : ℝ) = 1 / 2 ∧ (α₂' : ℝ) = 1 / 4 ∧ (α₂ : ℝ) = max ((α₂' : ℝ) - (α₁ : ℝ)) 0 ∧
      let g := intentConfidence G
      let P := predictedActionSet g uStar (3 / 5) 1
      (∀ x : EuclideanSpace ℝ (Fin 2), (P x).ncard = 1) ∧
      miscoverageRisk D uStar P = 3 / 8 ∧
      miscoverageRisk D uStar P ≤ (α₁ : ℝ) ∧
      helpRisk D (Z := Fin 2) P = 0 ∧
      helpRisk D (Z := Fin 2) P ≤ (α₂ : ℝ) ∧
      (α₂' : ℝ) < D.real (miscoverageEvent uStar P ∪ helpEvent (Z := Fin 2) P) ∧
      (∀ (M : ℕ) (cal : Fin M → EuclideanSpace ℝ (Fin 2) × Fin 2),
        rcipHBPValue (helpLoss (Z := Fin 2) P) α₂ cal = 1) ∧
      (∀ (M : ℕ) (J : Finset ι) (branch : ι → List (ℝ × ℝ)) {δ : ℝ},
        J.Nonempty → δ < 1 → ∀ cal : Fin M → EuclideanSpace ℝ (Fin 2) × Fin 2,
          fixedSequenceSet J branch (fun ψ : ℝ × ℝ ↦ pairRiskPValue
            (rcipHBPValue (miscoverageLoss uStar (predictedActionSet g uStar ψ.1 ψ.2)) α₁ cal)
            (rcipHBPValue (helpLoss (Z := Fin 2) (predictedActionSet g uStar ψ.1 ψ.2)) α₂ cal))
            δ = ∅) := by
  classical
  let s : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin 2 :=
    fun i ↦ if i = 0 then (!₂[-1, 0], 0) else (!₂[1, 0], 0)
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 8 else 5 / 8
  have hw : ∀ i, 0 ≤ w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hsum : ∑ i : Fin 2, w i = 1 := by simp [Fin.sum_univ_two, w]; norm_num
  let D := weightedDirac w s
  have hProb : IsProbabilityMeasure D := isProbabilityMeasure_weightedDirac hw hsum s
  let α₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let α₂' : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hα₂ : ((0 : unitInterval) : ℝ) = max ((α₂' : ℝ) - (α₁ : ℝ)) 0 := by norm_num [α₁, α₂']
  have hg : ∀ θ z, Measurable (fun xBar ↦ intentConfidence signSplitLogits θ xBar z) :=
    fun θ z ↦ measurable_intentConfidence (measurable_signSplitLogits θ) z
  let g := intentConfidence signSplitLogits
  let P := predictedActionSet g planarIntentAction (3 / 5) 1
  have hPosP : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ x 0 → P x = {planarIntentAction 0} :=
    fun x hx ↦ by
      have hg0 : signSplitLogits 1 x 0 = Real.log 2 := by
        simp only [signSplitLogits, ↓reduceIte]
        rw [Set.indicator_of_mem (show x ∈ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} from hx)]
        ring
      obtain ⟨h0, h1⟩ := aggScore_planar_pos_log2 signSplitLogits 1 x hg0
        (by simp [signSplitLogits])
      ext u; simp only [P, mem_predictedActionSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨z, hu, hz⟩ ↦ ?_, fun hu ↦ ⟨0, hu, by linarith⟩⟩
      fin_cases z <;> simp only [Fin.zero_eta, Fin.mk_one] at hu hz
      · exact hu
      · linarith
  have hNegP : ∀ x : EuclideanSpace ℝ (Fin 2), ¬ 0 ≤ x 0 → P x = {planarIntentAction 1} :=
    fun x hx ↦ by
      have hg0 : signSplitLogits 1 x 0 = -Real.log 2 := by
        simp only [signSplitLogits, ↓reduceIte]
        rw [Set.indicator_of_notMem
          (show x ∉ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} from hx)]
        ring
      obtain ⟨h0, h1⟩ := aggScore_planar_neg_log2 signSplitLogits 1 x hg0
        (by simp [signSplitLogits])
      ext u; simp only [P, mem_predictedActionSet_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨z, hu, hz⟩ ↦ ?_, fun hu ↦ ⟨1, hu, by linarith⟩⟩
      fin_cases z <;> simp only [Fin.zero_eta, Fin.mk_one] at hu hz
      · linarith
      · exact hu
  have hNcard : ∀ x : EuclideanSpace ℝ (Fin 2), (P x).ncard = 1 := fun x ↦ by
    by_cases hx : 0 ≤ x 0
    · rw [hPosP x hx, Set.ncard_singleton]
    · rw [hNegP x hx, Set.ncard_singleton]
  have hHelpEmpty : helpEvent (Z := Fin 2) P = ∅ := by ext p; simp [hNcard p.1]
  have hHelpRisk : helpRisk D (Z := Fin 2) P = 0 := by
    rw [helpRisk_def, hHelpEmpty, measureReal_empty]
  let E := miscoverageEvent planarIntentAction P
  have hMeasE : MeasurableSet E :=
    measurableSet_miscoverageEvent_predictedActionSet planarIntentAction (3 / 5) (hg 1)
  have hs0E : s 0 ∈ E := by
    rw [mem_miscoverageEvent_iff]
    have hx : ¬ (0 : ℝ) ≤ (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) 0 := by simp
    rw [show P (s 0).1 = {planarIntentAction 1} from hNegP !₂[-1, 0] hx, Set.mem_singleton_iff]
    exact fun hEq ↦ absurd (planarIntentAction_injective hEq) (by decide)
  have hs1E : s 1 ∉ E := by
    rw [mem_miscoverageEvent_iff, not_not]
    have hx : (0 : ℝ) ≤ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) 0 := by simp
    rw [show P (s 1).1 = {planarIntentAction 0} from hPosP !₂[1, 0] hx]
    exact Set.mem_singleton _
  have hDE : D.real E = 3 / 8 := by
    rw [weightedDirac_real_apply hw s hMeasE, Fin.sum_univ_two]; simp [hs0E, hs1E, w]
  have hUnion : (α₂' : ℝ) < D.real (E ∪ helpEvent (Z := Fin 2) P) := by
    rw [hHelpEmpty, Set.union_empty, hDE]; norm_num [α₂']
  have hZeroPVal : ∀ (M : ℕ) (cal : Fin M → EuclideanSpace ℝ (Fin 2) × Fin 2),
      rcipHBPValue (helpLoss (Z := Fin 2) P) (0 : unitInterval) cal = 1 := fun M cal ↦
    rcipHBPValue_zero_target_eq_one (fun p ↦ (helpLoss_mem_Icc P p).1) cal
  have hEmptyCal : ∀ (M : ℕ) (J : Finset ι) (branch : ι → List (ℝ × ℝ)) {δ : ℝ},
      J.Nonempty → δ < 1 → ∀ cal : Fin M → EuclideanSpace ℝ (Fin 2) × Fin 2,
        fixedSequenceSet J branch (fun ψ : ℝ × ℝ ↦ pairRiskPValue
          (rcipHBPValue (miscoverageLoss planarIntentAction
            (predictedActionSet g planarIntentAction ψ.1 ψ.2)) α₁ cal)
          (rcipHBPValue (helpLoss (Z := Fin 2)
            (predictedActionSet g planarIntentAction ψ.1 ψ.2)) (0 : unitInterval) cal)) δ = ∅ := by
    intro M J branch δ hJ hδ cal
    ext φ; simp only [mem_fixedSequenceSet_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro j _ idx _ hall
    have hle := (pairRiskPValue_le_iff.mp (hall idx le_rfl)).2
    have h1 := rcipHBPValue_zero_target_eq_one
      (loss := helpLoss (Z := Fin 2)
        (predictedActionSet g planarIntentAction (branch j)[idx].1 (branch j)[idx].2))
      (fun p ↦ (helpLoss_mem_Icc _ p).1) cal
    rw [h1] at hle
    have hJ1 : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ.card_pos
    have hdiv : δ / (J.card : ℝ) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  exact ⟨D, signSplitLogits, planarIntentAction, α₁, α₂', 0, hProb,
    planarIntentAction_injective, hg, rfl, rfl, hα₂, hNcard,
    by rw [miscoverageRisk_def, hDE],
    by rw [miscoverageRisk_def, hDE]; norm_num [α₁],
    hHelpRisk,
    by rw [hHelpRisk]; exact (0 : unitInterval).2.1,
    hUnion, hZeroPVal, hEmptyCal⟩

end Papers.arxiv_2403_15959
