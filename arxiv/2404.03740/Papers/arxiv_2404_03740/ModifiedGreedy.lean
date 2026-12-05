module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03740.BudgetGreedy
public import Papers.arxiv_2404_03740.MartingaleConcentration
public import Papers.arxiv_2404_03740.PredictableEfficiency

/-!
# High-Probability Performance of Modified Randomized Greedy

Formalizes the high-probability performance guarantee for Modified Randomized Greedy (`MRG`), its
uniform-cost specialization, a finite-carrier counterexample to the subset-trajectory martingale
formulation under `\label{ass:mar}`, and a non-degenerate intended-domain witness.

## Main declarations

* `Papers.arxiv_2404_03740.measureReal_mrgRun_approx_ge`,
  `Papers.arxiv_2404_03740.measureReal_mrgRun_approx_ge_of_const_cost`
* `Papers.arxiv_2404_03740.exists_counterexample_mrg_martingale_bound`
* `Papers.arxiv_2404_03740.exists_nontrivial_mrgRun_high_prob_witness`

## Source correspondence

Formalizes `\label{thm:mrg-mar}` and `\label{eq:thm:app-factor-mar}` (`main.tex:365–377`) of
`main.tex` (`arXiv:2404.03740v2`).

## Formalization Notes

* Under `\label{ass:mar}` (`main.tex:345–371`, `arXiv:2404.03740v2`), a step-efficiency martingale
  `η` can drop at step `1` and remain low with zero subsequent drift, violating
  `\label{eq:thm:app-factor-mar}` on a `32`-sensor unit-cost modular instance
  (`exists_counterexample_mrg_martingale_bound`). Conditional cost-weighted step-efficiency drift
  `0 ≤ P[C_t (η_t - μ) | ℱ_t]` on active steps yields `\label{eq:thm:app-factor-mar}`
  (`measureReal_mrgRun_approx_ge`).
-/

public section

namespace Papers.arxiv_2404_03740

open MeasureTheory ProbabilityTheory

section HighProbMRG
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω]

private lemma measurableSet_prefix_eq {ℱ : Filtration ℕ mΩ} {R : ℕ → Ω → Finset E}
    (hR : IsAdaptedPoolSeq ℱ R) (k : ℕ) (p : Fin k → Finset E) :
    MeasurableSet[ℱ k] {ω | (fun i : Fin k ↦ R i.val ω) = p} := by
  rw [show {ω | (fun i : Fin k ↦ R i.val ω) = p} = ⋂ i : Fin k, {ω | R i.val ω = p i} by
    ext ω; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦ ℱ.mono (Nat.succ_le_of_lt i.isLt) _ (hR i.val (p i))

private lemma stronglyMeasurable_of_prefix [Finite E] {ℱ : Filtration ℕ mΩ}
    {R : ℕ → Ω → Finset E} (hR : IsAdaptedPoolSeq ℱ R) (k : ℕ) (g : (Fin k → Finset E) → ℝ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ g (fun i : Fin k ↦ R i.val ω)) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E; let φ : Ω → (Fin k → Finset E) := fun ω i ↦ R i.val ω
  rw [show (fun ω ↦ g (φ ω)) = ∑ p : Fin k → Finset E, {ω | φ ω = p}.indicator (fun _ ↦ g p) by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (φ ω)]
    · simp
    · intro p _ hne; exact Set.indicator_of_notMem (by simpa using Ne.symm hne) _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem]
  exact Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦
    stronglyMeasurable_const.indicator (measurableSet_prefix_eq hR k p)

private lemma measurableSet_of_prefix_pred [Finite E] {ℱ : Filtration ℕ mΩ}
    {R : ℕ → Ω → Finset E} (hR : IsAdaptedPoolSeq ℱ R) (k : ℕ) (Q : (Fin k → Finset E) → Prop) :
    MeasurableSet[ℱ k] {ω | Q (fun i : Fin k ↦ R i.val ω)} := by
  classical
  let _ : Fintype E := Fintype.ofFinite E; let φ : Ω → (Fin k → Finset E) := fun ω i ↦ R i.val ω
  rw [show {ω | Q (φ ω)} = ⋃ p ∈ (Finset.univ : Finset (Fin k → Finset E)).filter Q,
    {ω | φ ω = p} by ext ω; simp]
  exact Finset.measurableSet_biUnion _ fun p _ ↦ measurableSet_prefix_eq hR k p

private def extPoolPrefix {k : ℕ} (p : Fin k → Finset E) (s : ℕ) : Finset E :=
  if hs : s < k then p ⟨s, hs⟩ else ∅

private lemma stronglyMeasurable_mrgStepCost [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) {ℱ : Filtration ℕ mΩ} {R : ℕ → Ω → Finset E}
    (hR : IsAdaptedPoolSeq ℱ R) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ mrgStepCost f c B (fun s ↦ R s ω) t) := by
  rw [show (fun ω ↦ mrgStepCost f c B (fun s ↦ R s ω) t) =
      fun ω ↦ mrgStepCost f c B (extPoolPrefix (fun i : Fin (t + 1) ↦ R i.val ω)) t from
    funext fun ω ↦ mrgStepCost_congr f c B fun s hs ↦ by simp [extPoolPrefix, Nat.lt_succ_of_le hs]]
  exact stronglyMeasurable_of_prefix hR (t + 1) (fun p ↦ mrgStepCost f c B (extPoolPrefix p) t)

private lemma stronglyMeasurable_mrgStepEff [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (c : E → ℝ) (B : ℝ) {ℱ : Filtration ℕ mΩ} {R : ℕ → Ω → Finset E}
    (hR : IsAdaptedPoolSeq ℱ R) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ mrgStepEff f c B (fun s ↦ R s ω) t) := by
  rw [show (fun ω ↦ mrgStepEff f c B (fun s ↦ R s ω) t) =
      fun ω ↦ mrgStepEff f c B (extPoolPrefix (fun i : Fin (t + 1) ↦ R i.val ω)) t from
    funext fun ω ↦ mrgStepEff_congr f c B fun s hs ↦ by simp [extPoolPrefix, Nat.lt_succ_of_le hs]]
  exact stronglyMeasurable_of_prefix hR (t + 1) (fun p ↦ mrgStepEff f c B (extPoolPrefix p) t)

private lemma measurableSet_lt_mrgBudgetStop [Fintype E] [DecidableEq E]
    (f : Finset E → ℝ) (c : E → ℝ) {B : ℝ} (hBuniv : B ≤ setCost c Finset.univ)
    {ℱ : Filtration ℕ mΩ} {R : ℕ → Ω → Finset E} (hR : IsAdaptedPoolSeq ℱ R) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | t < mrgBudgetStop f c B (fun s ↦ R s ω)} := by
  let Q : (Fin t → Finset E) → Prop := fun p ↦
    ∀ m ≤ t, m ≤ Fintype.card E → ∑ s ∈ Finset.range m, mrgStepCost f c B (extPoolPrefix p) s < B
  rw [show {ω | t < mrgBudgetStop f c B (fun s ↦ R s ω)} = {ω | Q (fun i : Fin t ↦ R i.val ω)} by
    ext ω; simp only [Set.mem_ofPred_eq, lt_mrgBudgetStop_iff f c hBuniv, Q]
    refine forall_congr' fun m ↦ imp_congr_right fun hmt ↦ imp_congr_right fun _ ↦ ?_
    have hsum : ∑ s ∈ Finset.range m, mrgStepCost f c B (fun r ↦ R r ω) s =
        ∑ s ∈ Finset.range m,
          mrgStepCost f c B (extPoolPrefix (fun i : Fin t ↦ R i.val ω)) s :=
      Finset.sum_congr rfl fun s hs ↦ mrgStepCost_congr f c B fun r hr ↦ by
        simp [extPoolPrefix, hr.trans_lt ((Finset.mem_range.mp hs).trans_le hmt)]
    rw [hsum]]
  exact measurableSet_of_prefix_pred hR t Q

/-- **High-probability performance guarantee for Modified Randomized Greedy**: let `f` be normalized
and weak submodular with `1 ≤ weakSubmodularityConst f`, let `0 < c j ≤ B` and `0 < B`, and let `R`
be an `ℱ`-adapted candidate-pool sequence whose cost-weighted step-efficiency residual
`mrgStepCost * (mrgStepEff - μ)` (`μ ∈ [0, 1]`) has nonnegative conditional expectation given `ℱ t`
on `{t < mrgBudgetStop}`. Then for every `0 < δ < 1` and budget-feasible `S_opt` with
`0 < f S_opt`, `mrgRun` is budget-feasible everywhere and achieves the approximation ratio
`(1 - exp (-1 / w_f * (μ - c_max / B * √(U / 2 * log (1 / δ))))) / (2 * w_f ^ 2)` with probability
at least `1 - δ`. -/
theorem measureReal_mrgRun_approx_ge {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype E] [DecidableEq E] {f : Finset E → ℝ} (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hw1 : 1 ≤ weakSubmodularityConst f) {c : E → ℝ} {B : ℝ} (hc0 : ∀ j, 0 < c j)
    (hcB : ∀ j, c j ≤ B) (hB0 : 0 < B) {ℱ : Filtration ℕ mΩ} {R : ℕ → Ω → Finset E}
    (hR : IsAdaptedPoolSeq ℱ R) {μ : ℝ} (hμ : μ ∈ Set.Icc 0 1)
    (hdrift : ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
      t < mrgBudgetStop f c B (fun s ↦ R s ω) →
        0 ≤ P[fun ω' ↦ mrgStepCost f c B (fun s ↦ R s ω') t *
          (mrgStepEff f c B (fun s ↦ R s ω') t - μ) | ℱ t] ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {S_opt : Finset E} (hS_opt : setCost c S_opt ≤ B)
    (hf_pos : 0 < f S_opt) :
    (∀ ω, setCost c (mrgRun f c B (fun t ↦ R t ω)) ≤ B) ∧
    1 - δ ≤ P.real {ω |
      (1 - Real.exp (-1 / weakSubmodularityConst f *
        (μ - maxCost c / B *
          Real.sqrt ((budgetCardBound c B : ℝ) / 2 * Real.log (1 / δ))))) /
        (2 * weakSubmodularityConst f ^ 2) ≤
        f (mrgRun f c B (fun t ↦ R t ω)) / f S_opt} := by
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j ↦ (hc0 j).le
  refine ⟨fun ω ↦ setCost_mrgRun_le f c hB0.le _, ?_⟩
  let w := weakSubmodularityConst f
  have hw_pos : 0 < w := zero_lt_one.trans_le hw1
  have hden_pos : 0 < 2 * w ^ 2 := by positivity
  let U := budgetCardBound c B
  let rhs := (1 - Real.exp (-1 / w *
      (μ - maxCost c / B * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))))) / (2 * w ^ 2)
  let Good : Set Ω := {ω | rhs ≤ f (mrgRun f c B (fun t ↦ R t ω)) / f S_opt}
  by_cases hBuniv : B ≤ setCost c Finset.univ
  · let τ : Ω → ℕ := fun ω ↦ mrgBudgetStop f c B (fun s ↦ R s ω)
    let C : ℕ → Ω → ℝ := fun t ω ↦ mrgStepCost f c B (fun s ↦ R s ω) t
    let η : ℕ → Ω → ℝ := fun t ω ↦ mrgStepEff f c B (fun s ↦ R s ω) t
    have htail := measureReal_stopped_cost_eff_lt_le_of_mem_Icc
      (fun ω ↦ mrgBudgetStop_le_card f c B _)
      (fun ω ↦ mrgBudgetStop_le_budgetCardBound f hc_nonneg hB0 _)
      (fun t _ ↦ measurableSet_lt_mrgBudgetStop f c hBuniv hR t) (maxCost_nonneg hc_nonneg) hμ
      (fun t _ ↦ stronglyMeasurable_mrgStepCost f c B hR t)
      (fun t _ ↦ stronglyMeasurable_mrgStepEff f c B hR t)
      (fun t _ ↦ ae_of_all _ fun ω ↦ mrgStepCost_mem_Icc f hc_nonneg B _ t)
      (fun t _ ↦ ae_of_all _ fun ω ↦ mrgStepEff_mem_Icc hf.monotone hc0 B _ t) hdrift hδ0 hδ1
    let Bad : Set Ω := {ω | ∑ t ∈ Finset.range (τ ω), C t ω * η t ω <
      μ * (∑ t ∈ Finset.range (τ ω), C t ω) -
        maxCost c * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))}
    have hcov : Set.univ ⊆ Good ∪ Bad := fun ω _ ↦ by
      by_cases hbad : ω ∈ Bad; · exact Or.inr hbad
      refine Or.inl ?_
      have hge_B := (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (le_sum_mrgBudgetStop f c hBuniv _) hμ.1) _).trans
        (not_lt.mp hbad)
      have hcontr := one_sub_exp_mul_le_mrgPrefixSet hf hf0 hw1 le_rfl hc0 hB0 (fun s ↦ R s ω)
        hS_opt
      have hcomb := mrgPrefixSet_mrgBudgetStop_le_two_mul_sq_mrgRun hf hf0 hw1 le_rfl hc_nonneg hcB
        hB0 (fun s ↦ R s ω)
      have hexp_le : Real.exp (-(∑ t ∈ Finset.range (τ ω), C t ω * η t ω) / (w * B)) ≤
          Real.exp (-1 / w * (μ - maxCost c / B * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ)))) := by
        rw [Real.exp_le_exp, neg_div]
        have hdiv := div_le_div_of_nonneg_right hge_B (mul_pos hw_pos hB0).le
        have halg : -(μ * B - maxCost c * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))) / (w * B) =
            -1 / w * (μ - maxCost c / B * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))) := by
          field_simp [hw_pos.ne', hB0.ne']
        rw [neg_div] at halg; linarith
      have hchain : (1 - Real.exp (-1 / w *
          (μ - maxCost c / B * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))))) * f S_opt ≤
          2 * w ^ 2 * f (mrgRun f c B (fun t ↦ R t ω)) :=
        ((mul_le_mul_of_nonneg_right (by linarith) hf_pos.le).trans hcontr).trans hcomb
      change rhs ≤ f (mrgRun f c B (fun t ↦ R t ω)) / f S_opt
      dsimp only [rhs]; rw [div_le_div_iff₀ hden_pos hf_pos]; linarith
    have h1 : P.real Set.univ = 1 := by rw [Measure.real, measure_univ, ENNReal.toReal_one]
    change 1 - δ ≤ P.real Good
    linarith [(measureReal_mono (μ := P) hcov).trans (measureReal_union_le Good Bad),
      show P.real Bad ≤ δ from htail]
  · push Not at hBuniv
    have hall : Good = Set.univ := by
      ext ω; simp only [Set.mem_univ, iff_true, Good, Set.mem_ofPred_eq]
      have hloop : mrgLoopSet f c B (fun t ↦ R t ω) = Finset.univ := by
        rw [mrgLoopSet_def, mrgState_fst_eq_mrgPrefixSet_of_sum_le f hc_nonneg _ le_rfl
          ((sum_range_card_mrgStepCost f c B _).trans_le hBuniv.le), mrgPrefixSet_card_eq_univ]
      have hge_opt := ((hf.monotone (Finset.subset_univ S_opt)).trans_eq
        (congrArg f hloop.symm)).trans (mrgLoopSet_le_mrgRun f c B _)
      have hrhs_le_one : rhs ≤ 1 := by
        dsimp only [rhs]; rw [div_le_one hden_pos]
        nlinarith [Real.exp_pos (-1 / w *
          (μ - maxCost c / B * Real.sqrt ((U : ℝ) / 2 * Real.log (1 / δ))))]
      exact hrhs_le_one.trans ((one_le_div hf_pos).mpr hge_opt)
    change 1 - δ ≤ P.real Good; rw [hall, Measure.real, measure_univ, ENNReal.toReal_one]; linarith

/-- **Uniform-cost specialization of `measureReal_mrgRun_approx_ge`**: under uniform positive sensor
costs `c = fun _ ↦ c₀` (`0 < c₀ ≤ B`), conditional step-efficiency drift `μ ≤ P[mrgStepEff | ℱ t]`
on `{t < mrgBudgetStop}` directly implies the high-probability bound for `mrgRun`. -/
theorem measureReal_mrgRun_approx_ge_of_const_cost {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype E] [DecidableEq E] {f : Finset E → ℝ} (hf : IsWeakSubmodular f) (hf0 : f ∅ = 0)
    (hw1 : 1 ≤ weakSubmodularityConst f) {c₀ B : ℝ} (hc0 : 0 < c₀) (hcB : c₀ ≤ B)
    {ℱ : Filtration ℕ mΩ} {R : ℕ → Ω → Finset E} (hR : IsAdaptedPoolSeq ℱ R) {μ : ℝ}
    (hμ : μ ∈ Set.Icc 0 1)
    (hdrift : ∀ t < Fintype.card E, ∀ᵐ ω ∂P,
      t < mrgBudgetStop f (fun _ ↦ c₀) B (fun s ↦ R s ω) →
        μ ≤ P[fun ω' ↦ mrgStepEff f (fun _ ↦ c₀) B (fun s ↦ R s ω') t | ℱ t] ω)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {S_opt : Finset E}
    (hS_opt : setCost (fun _ ↦ c₀) S_opt ≤ B) (hf_pos : 0 < f S_opt) :
    (∀ ω, setCost (fun _ ↦ c₀) (mrgRun f (fun _ ↦ c₀) B (fun t ↦ R t ω)) ≤ B) ∧
    1 - δ ≤ P.real {ω |
      (1 - Real.exp (-1 / weakSubmodularityConst f *
        (μ - maxCost (fun _ : E ↦ c₀) / B *
          Real.sqrt ((budgetCardBound (fun _ : E ↦ c₀) B : ℝ) / 2 * Real.log (1 / δ))))) /
        (2 * weakSubmodularityConst f ^ 2) ≤
        f (mrgRun f (fun _ ↦ c₀) B (fun t ↦ R t ω)) / f S_opt} := by
  let c : E → ℝ := fun _ ↦ c₀
  refine measureReal_mrgRun_approx_ge hf hf0 hw1 (fun _ ↦ hc0) (fun _ ↦ hcB) (hc0.trans_le hcB)
    hR hμ (fun t ht ↦ ?_) hδ0 hδ1 hS_opt hf_pos
  let ηt : Ω → ℝ := fun ω' ↦ mrgStepEff f c B (fun s ↦ R s ω') t
  have hη_int : Integrable ηt P := Integrable.of_mem_Icc 0 1
    ((stronglyMeasurable_mrgStepEff f c B hR t).mono (ℱ.le (t + 1))).aemeasurable
    (ae_of_all _ fun ω' ↦ mrgStepEff_mem_Icc hf.monotone (fun _ ↦ hc0) B _ t)
  rw [show (fun ω' ↦ mrgStepCost f c B (fun s ↦ R s ω') t * (ηt ω' - μ)) =
      fun ω' ↦ c₀ * (ηt ω' - μ) from funext fun ω' ↦ by
    rw [mrgStepCost_of_nonempty f c B _ ((mrgState_snd_nonempty_iff f c B _ t).mpr ht)]]
  filter_upwards [condExp_smul (m := ℱ t) (μ := P) c₀ (ηt - fun _ ↦ μ),
    condExp_sub hη_int (integrable_const μ) (ℱ t), hdrift t ht] with ω hsm hsub hd hlt
  have hsm' : P[fun ω' ↦ c₀ * (ηt ω' - μ) | ℱ t] ω = c₀ * P[ηt - fun _ ↦ μ | ℱ t] ω := hsm
  rw [hsm', hsub, Pi.sub_apply, condExp_const (ℱ.le t)]
  exact mul_nonneg hc0.le (sub_nonneg.mpr (hd hlt))
end HighProbMRG

private lemma subset_sdiff_nonempty {E : Type*} [DecidableEq E] {T A : Finset E}
    (hcard : A.card < T.card) : (T \ A).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦
    hcard.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h))

section UnitCostModularEngine
variable {E : Type*} [Fintype E] [DecidableEq E]
private lemma unitCost_mrgLoopSet_and_stop (f : Finset E → ℝ) {K : ℕ} (hK : K ≤ Fintype.card E)
    {B : ℝ} (hBK : B = (K : ℝ)) (R : ℕ → Finset E) :
    mrgLoopSet f (fun _ ↦ 1) B R = mrgPrefixSet f (fun _ ↦ 1) B R K ∧
      mrgBudgetStop f (fun _ ↦ 1) B R = K := by
  subst hBK
  have hsum_m : ∀ m ≤ Fintype.card E,
      ∑ s ∈ Finset.range m, mrgStepCost f (fun _ ↦ 1) (K : ℝ) R s = (m : ℝ) := fun m hm ↦ by
    rw [← (card_and_setCost_mrgPrefixSet f (fun _ ↦ 1) (K : ℝ) R hm).2, setCost_const_one,
      (card_and_setCost_mrgPrefixSet f (fun _ ↦ 1) (K : ℝ) R hm).1]
  have hSK := mrgState_fst_eq_mrgPrefixSet_of_sum_le f (fun _ ↦ zero_le_one) R hK (hsum_m K hK).le
  have hstay : ∀ d, (mrgState f (fun _ ↦ 1) (K : ℝ) R (K + d)).1 =
      (mrgState f (fun _ ↦ 1) (K : ℝ) R K).1 := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      by_cases hX : (mrgState f (fun _ ↦ 1) (K : ℝ) R (K + d)).2.Nonempty
      · have hcostK : setCost (fun _ ↦ 1) (mrgState f (fun _ ↦ 1) (K : ℝ) R (K + d)).1 = K := by
          rw [ih, hSK, setCost_const_one, (card_and_setCost_mrgPrefixSet _ _ _ R hK).1]
        rw [Nat.add_succ, mrgState_succ_of_nonempty _ _ _ _ hX]; dsimp only
        rw [ite_eq_right_iff.mpr fun hle ↦ by linarith, ih]
      · rw [Nat.add_succ, mrgState_succ_of_not_nonempty _ _ _ _ hX, ih]
  refine ⟨by rw [mrgLoopSet_def, show Fintype.card E = K + (Fintype.card E - K) by omega,
    hstay, hSK], le_antisymm ?_ ?_⟩
  · have hex : ∃ m, m ≤ Fintype.card E ∧
        (K : ℝ) ≤ ∑ s ∈ Finset.range m, mrgStepCost f (fun _ ↦ 1) (K : ℝ) R s :=
      ⟨K, hK, (hsum_m K hK).ge⟩
    rw [mrgBudgetStop_def, dite_eq_left_of_eq_true (eq_true hex)]
    exact @Nat.find_min' _ (Classical.decPred _) hex K ⟨hK, (hsum_m K hK).ge⟩
  · by_contra! hlt
    have hge := le_sum_mrgBudgetStop f (fun _ ↦ 1) (B := (K : ℝ))
      (by simpa using (Nat.cast_le (α := ℝ)).mpr hK) R
    rw [hsum_m _ (mrgBudgetStop_le_card f (fun _ ↦ 1) (K : ℝ) R)] at hge
    exact hlt.not_ge (Nat.cast_le.mp hge)

private lemma modular_unit_mrgStep {w : E → ℝ} (hw1 : ∀ j, w j ≤ 1)
    {B : ℝ} {R : ℕ → Finset E} {t : ℕ} (ht : t < Fintype.card E)
    (hne : (R t \ mrgPrefixSet (fun S ↦ ∑ j ∈ S, w j) (fun _ ↦ 1) B R t).Nonempty)
    {v : ℝ} (hv : ∀ j ∈ R t \ mrgPrefixSet (fun S ↦ ∑ x ∈ S, w x) (fun _ ↦ 1) B R t, w j = v)
    (htop : ∃ j ∉ mrgPrefixSet (fun S ↦ ∑ x ∈ S, w x) (fun _ ↦ 1) B R t, w j = 1) :
    let f := fun S : Finset E ↦ ∑ j ∈ S, w j
    let hX := (mrgState_snd_nonempty_iff f (fun _ ↦ 1) B R t).mpr ht
    mrgChoice f (fun _ ↦ 1) B R t hX ∈ R t \ mrgPrefixSet f (fun _ ↦ 1) B R t ∧
      mrgStepEff f (fun _ ↦ 1) B R t = v := by
  intro f hX; let S := (mrgState f (fun _ ↦ 1) B R t).1; let X := (mrgState f (fun _ ↦ 1) B R t).2
  have heq_inter : R t ∩ X = R t \ mrgPrefixSet f (fun _ ↦ 1) B R t := by
    dsimp only [X]; rw [mrgState_snd_eq_univ_sdiff]; ext x; simp
  have hj_pool := mrgChoice_mem_pool f (fun _ ↦ 1) B R t hX
  rw [mrgPool_def, ite_eq_left_iff.mpr fun hn ↦ absurd (heq_inter ▸ hne) hn, heq_inter] at hj_pool
  have hmg : ∀ j ∈ X, marginalReturn f j S / 1 = w j := fun j hj ↦ by
    rw [div_one]; exact marginalReturn_finsetSum_of_notMem w
      (Finset.disjoint_right.mp (disjoint_mrgState f (fun _ ↦ 1) B R t) hj)
  obtain ⟨j_top, hj_top_not, hj_top_w⟩ := htop
  have hj_top_X : j_top ∈ X := by
    dsimp only [X]; rw [mrgState_snd_eq_univ_sdiff]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_top_not⟩
  have hmax_eq : X.sup' hX (fun j ↦ marginalReturn f j S / 1) = 1 :=
    le_antisymm (Finset.sup'_le hX _ fun j hj ↦ (hmg j hj).trans_le (hw1 j))
      (by have h1 := Finset.le_sup' (fun j ↦ marginalReturn f j S / 1) hj_top_X
          rwa [hmg j_top hj_top_X, hj_top_w] at h1)
  have hgot_eq := (hmg _ (mrgChoice_mem_snd f (fun _ ↦ 1) B R t hX)).trans (hv _ hj_pool)
  refine ⟨hj_pool, ?_⟩; rw [mrgStepEff_def, dite_eq_left_of_eq_true (eq_true hX)]
  change (if 0 < X.sup' hX (fun j ↦ marginalReturn f j S / 1) then
    (marginalReturn f (mrgChoice f (fun _ ↦ 1) B R t hX) S / 1) /
      X.sup' hX (fun j ↦ marginalReturn f j S / 1) else 1) = v
  rw [hmax_eq, hgot_eq]; norm_num

private lemma const_pool_traj {w : E → ℝ} (hw1 : ∀ j, w j ≤ 1) {H : Finset E} {K : ℕ}
    (hKH : K = H.card) (hK_card : K ≤ Fintype.card E) (hH_w : ∀ j ∈ H, w j = 1)
    {B : ℝ} {R : ℕ → Finset E} (hR : ∀ t < K, R t = H) :
    let f := fun S : Finset E ↦ ∑ j ∈ S, w j
    mrgPrefixSet f (fun _ ↦ 1) B R K = H ∧ ∀ t < K, mrgStepEff f (fun _ ↦ 1) B R t = 1 := by
  intro f
  have hstep_at : ∀ t < K, mrgPrefixSet f (fun _ ↦ 1) B R t ⊆ H →
      mrgPrefixSet f (fun _ ↦ 1) B R (t + 1) ⊆ H ∧ mrgStepEff f (fun _ ↦ 1) B R t = 1 := by
    intro t htK hsub; have htE : t < Fintype.card E := htK.trans_le hK_card; have hRt := hR t htK
    have hne : (R t \ mrgPrefixSet f (fun _ ↦ 1) B R t).Nonempty := by
      rw [hRt]; exact subset_sdiff_nonempty
        (by rw [(card_and_setCost_mrgPrefixSet f _ B R htE.le).1, ← hKH]; exact htK)
    obtain ⟨j_top, hj_top⟩ := hRt ▸ hne
    have hst := modular_unit_mrgStep hw1 htE hne
      (fun j hj ↦ hH_w j (hRt ▸ (Finset.mem_sdiff.mp hj).1))
      ⟨j_top, (Finset.mem_sdiff.mp hj_top).2, hH_w _ (Finset.mem_sdiff.mp hj_top).1⟩
    rw [mrgPrefixSet_succ_of_nonempty f _ B R ((mrgState_snd_nonempty_iff f _ B R t).mpr htE)]
    exact ⟨Finset.insert_subset (hRt ▸ (Finset.mem_sdiff.mp hst.1).1) hsub, hst.2⟩
  have hsub : ∀ k ≤ K, mrgPrefixSet f (fun _ ↦ 1) B R k ⊆ H := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ t ih => exact (hstep_at t (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))).1
  exact ⟨Finset.eq_of_subset_of_card_le (hsub K le_rfl)
    (by rw [(card_and_setCost_mrgPrefixSet f _ B R hK_card).1, hKH]),
    fun t htK ↦ (hstep_at t htK (hsub t htK.le)).2⟩

private lemma modular_first_low_val_le {w : E → ℝ} (hw1 : ∀ j, w j ≤ 1)
    {K : ℕ} (hK1 : 1 ≤ K) (hK_card : K ≤ Fintype.card E) {B v₀ v_rest : ℝ}
    {R : ℕ → Finset E} (hw_R0 : ∀ j ∈ R 0, w j = v₀)
    (hne0 : (R 0 \ mrgPrefixSet (fun S ↦ ∑ j ∈ S, w j) (fun _ ↦ 1) B R 0).Nonempty)
    (htop : ∃ j : E, w j = 1)
    (hrest : ∀ t, 1 ≤ t → t < K → ∀ (hX : (mrgState (fun S ↦ ∑ j ∈ S, w j)
      (fun _ ↦ 1) B R t).2.Nonempty),
      w (mrgChoice (fun S ↦ ∑ j ∈ S, w j) (fun _ ↦ 1) B R t hX) ≤ v_rest) :
    let f := fun S : Finset E ↦ ∑ j ∈ S, w j
    f (mrgPrefixSet f (fun _ ↦ 1) B R K) ≤ v₀ + (K - 1 : ℕ) * v_rest := by
  intro f; have ht0 : 0 < Fintype.card E := Nat.lt_of_lt_of_le Nat.zero_lt_one (hK1.trans hK_card)
  obtain ⟨e_top, he_top⟩ := htop
  have hst0 := modular_unit_mrgStep (v := v₀) hw1 ht0 hne0
    (fun j hj ↦ hw_R0 j (Finset.mem_sdiff.mp hj).1) ⟨e_top, by simp, he_top⟩
  let hX0 := (mrgState_snd_nonempty_iff f (fun _ ↦ 1) B R 0).mpr ht0
  have hA1 : f (mrgPrefixSet f (fun _ ↦ 1) B R 1) ≤ v₀ := by
    rw [mrgPrefixSet_succ_of_nonempty f _ B R hX0, mrgPrefixSet_zero, Finset.insert_empty]
    simp [f, hw_R0 _ (Finset.mem_sdiff.mp hst0.1).1]
  have hrec : ∀ d ≤ K - 1,
      f (mrgPrefixSet f (fun _ ↦ 1) B R (1 + d)) ≤ v₀ + (d : ℝ) * v_rest := fun d hd ↦ by
    induction d with
    | zero => simpa using hA1
    | succ m ih =>
      let t := 1 + m
      have htK : t < K := by omega
      have htE : t < Fintype.card E := htK.trans_le hK_card
      let hXt := (mrgState_snd_nonempty_iff f (fun _ ↦ 1) B R t).mpr htE
      rw [show 1 + (m + 1) = t + 1 by omega, mrgPrefixSet_succ_of_nonempty f _ B R hXt]
      dsimp [f]; rw [Finset.sum_insert (mrgChoice_notMem_mrgPrefixSet f (fun _ ↦ 1) B R hXt)]
      have hw_step := hrest t (by omega) htK hXt
      have hprev : ∑ j ∈ mrgPrefixSet f (fun _ ↦ 1) B R t, w j ≤ v₀ + (m : ℝ) * v_rest :=
        ih (by omega)
      push_cast; linarith
  simpa [show 1 + (K - 1) = K by omega] using hrec (K - 1) le_rfl
end UnitCostModularEngine

section MartingaleCounterexample
private noncomputable def cexWeight (j : Fin 32) : ℝ :=
  if j.val = 0 then 1 / 2 else if j.val < 16 then 1 / 20 else 1
private def cexHigh : Finset (Fin 32) := Finset.univ.filter fun j ↦ 16 ≤ j.val
private def cexBad : Finset (Fin 32) := Finset.univ.filter fun j ↦ j.val < 16
private def cexPool (t : ℕ) (b : Bool) : Finset (Fin 32) :=
  if t = 0 then (if b then cexHigh else {0})
  else if t < 16 then (if b then cexHigh else cexBad) else Finset.univ
private noncomputable def cexEta : ℕ → Bool → ℝ
  | 0 => fun _ ↦ 1 / 2
  | _ + 1 => fun b ↦ if b then 19 / 20 else 1 / 20
private lemma cexWeight_bounds (j : Fin 32) : 0 ≤ cexWeight j ∧ cexWeight j ≤ 1 := by
  dsimp [cexWeight]; split_ifs <;> constructor <;> norm_num
private lemma cexWeight_of_high {j : Fin 32} (hj : j ∈ cexHigh) : cexWeight j = 1 := by
  have h16 := (Finset.mem_filter.mp hj).2; dsimp [cexWeight]
  rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega]
private lemma cexWeight_of_bad_ne_zero {j : Fin 32} (hj : j ∈ cexBad) (hj0 : j ≠ 0) :
    cexWeight j = 1 / 20 := by
  have h16 := (Finset.mem_filter.mp hj).2; have h0v : j.val ≠ 0 := fun hv ↦ hj0 (Fin.ext hv)
  dsimp [cexWeight]
  rw [ite_eq_right_iff.mpr fun hv ↦ absurd hv h0v, ite_eq_left_iff.mpr fun hn ↦ absurd h16 hn]
private lemma card_cexSets : cexHigh.card = 16 ∧ cexBad.card = 16 := by decide

private lemma cex_false_props :
    let f := fun S : Finset (Fin 32) ↦ ∑ j ∈ S, cexWeight j
    mrgPrefixSet f (fun _ ↦ 1) 16 (fun s ↦ cexPool s false) 1 = {0} ∧
      f (mrgPrefixSet f (fun _ ↦ 1) 16 (fun s ↦ cexPool s false) 16) ≤ 5 / 4 ∧
      ∀ t < 16, cexEta t false ≤ mrgStepEff f (fun _ ↦ 1) 16 (fun s ↦ cexPool s false) t := by
  intro f
  have hc16 : (16 : ℕ) ≤ Fintype.card (Fin 32) := by rw [Fintype.card_fin]; omega
  have ht0 : 0 < Fintype.card (Fin 32) := by omega
  let R := fun s ↦ cexPool s false
  have hne0 : (R 0 \ mrgPrefixSet f (fun _ ↦ 1) 16 R 0).Nonempty := by simp [R, cexPool]
  have hst0 := modular_unit_mrgStep (v := 1 / 2) (fun j ↦ (cexWeight_bounds j).2) ht0 hne0
    (fun j hj ↦ by
      have hj0 : j = 0 := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hj).1
      rw [hj0]; simp [cexWeight])
    ⟨⟨16, by omega⟩, by simp, cexWeight_of_high (by simp [cexHigh])⟩
  have hA1 : mrgPrefixSet f (fun _ ↦ 1) 16 R 1 = {0} := by
    have hj0 : mrgChoice f (fun _ ↦ 1) 16 R 0 ((mrgState_snd_nonempty_iff f _ 16 R 0).mpr ht0) =
        0 := Finset.mem_singleton.mp (Finset.mem_sdiff.mp hst0.1).1
    rw [mrgPrefixSet_succ_of_nonempty f _ 16 R ((mrgState_snd_nonempty_iff f _ 16 R 0).mpr ht0),
      mrgPrefixSet_zero, hj0, Finset.insert_empty]
  have hstep_pos : ∀ (t : ℕ) (_ : 1 ≤ t) (ht16 : t < 16),
      let htE : t < Fintype.card (Fin 32) := ht16.trans_le hc16
      cexWeight (mrgChoice f (fun _ ↦ 1) 16 R t
        ((mrgState_snd_nonempty_iff f _ 16 R t).mpr htE)) = 1 / 20 ∧
      mrgStepEff f (fun _ ↦ 1) 16 R t = 1 / 20 := by
    intro t ht1 ht16 htE
    have hRt : R t = cexBad := by
      dsimp [R, cexPool]
      rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_left_iff.mpr fun _ ↦ by omega]
    have hne : (R t \ mrgPrefixSet f (fun _ ↦ 1) 16 R t).Nonempty := by
      rw [hRt]; exact subset_sdiff_nonempty
        (by rw [(card_and_setCost_mrgPrefixSet f _ 16 R htE.le).1, card_cexSets.2]; exact ht16)
    obtain ⟨j_top, hj_top⟩ := subset_sdiff_nonempty (T := cexHigh)
      (A := mrgPrefixSet f (fun _ ↦ 1) 16 R t) (by
        rw [(card_and_setCost_mrgPrefixSet f (fun _ ↦ 1) 16 R htE.le).1, card_cexSets.1]
        exact ht16)
    have hw_sdiff : ∀ j ∈ R t \ mrgPrefixSet f (fun _ ↦ 1) 16 R t, cexWeight j = 1 / 20 :=
      fun j hj ↦ cexWeight_of_bad_ne_zero (hRt ▸ (Finset.mem_sdiff.mp hj).1) fun heq ↦
        (Finset.mem_sdiff.mp hj).2 (monotone_mrgPrefixSet f _ 16 R ht1
          (by rw [hA1, heq]; exact Finset.mem_singleton_self 0))
    have hst := modular_unit_mrgStep (v := 1 / 20) (fun j ↦ (cexWeight_bounds j).2) htE hne hw_sdiff
      ⟨j_top, (Finset.mem_sdiff.mp hj_top).2, cexWeight_of_high (Finset.mem_sdiff.mp hj_top).1⟩
    exact ⟨hw_sdiff _ hst.1, hst.2⟩
  have hval_le := modular_first_low_val_le (fun j ↦ (cexWeight_bounds j).2) (by omega : 1 ≤ 16)
    hc16 (B := 16) (v₀ := 1 / 2) (v_rest := 1 / 20) (R := R)
    (fun j hj ↦ by rw [Finset.mem_singleton.mp hj]; simp [cexWeight]) hne0
    ⟨⟨16, by omega⟩, cexWeight_of_high (by simp [cexHigh])⟩
    fun t ht1 ht16 _ ↦ (hstep_pos t ht1 ht16).1.le
  refine ⟨hA1, by norm_num at hval_le; exact hval_le, fun t ht16 ↦ ?_⟩
  cases t with
  | zero => rw [hst0.2]; norm_num [cexEta]
  | succ k => rw [(hstep_pos (k + 1) (by omega) ht16).2]; norm_num [cexEta]

/-- **Counterexample to the unrepaired subset-martingale concentration bound**: on `Fin 32` with
unit sensor costs, budget `B = 16`, normalized monotone submodular objective `f` (`w_f = 1`),
global optimal budget-feasible subset `S_opt` (`f S_opt = 16`), and a `(0, 1]`-valued process `η`
that forms a martingale with respect to the exact `MRG` subset trajectory `S^{(t)}` (`η 0 = 1 / 2`,
bounded increments, and step-efficiency inequality holding at every iteration), the event where
`MRG` achieves the formula bound at `μ = 1 / 2` and `δ = 1 / 4` has probability `1 / 2 < 1 - δ`. -/
theorem exists_counterexample_mrg_martingale_bound :
    let _ : MeasurableSpace (Finset (Fin 32)) := ⊤
    ∃ (f : Finset (Fin 32) → ℝ) (c : Fin 32 → ℝ) (B μ δ : ℝ) (S_opt : Finset (Fin 32))
      (R : ℕ → Bool → Finset (Fin 32)) (η : ℕ → Bool → ℝ) (β : ℕ → ℝ)
      (hS : ∀ t, Measurable (fun b ↦ (mrgState f c B (fun s ↦ R s b) t).1)),
      IsPolymatroidFn f ∧ weakSubmodularityConst f = 1 ∧ (∀ j, c j = 1) ∧ B = 16 ∧
      setCost c S_opt ≤ B ∧ 0 < f S_opt ∧ (∀ S, setCost c S ≤ B → f S ≤ f S_opt) ∧
      IsStepEffMartingale η (fun t b ↦ (mrgState f c B (fun s ↦ R s b) t).1) hS
        azumaCounterexampleMeasure ∧
      η 0 = (fun _ ↦ μ) ∧ 0 ≤ μ ∧ (∀ t, ∫ b, η t b ∂azumaCounterexampleMeasure ≥ μ) ∧
      (∀ t b, |η (t + 1) b - η t b| ≤ β (t + 1)) ∧
      (∀ t b (hX : (mrgState f c B (fun s ↦ R s b) t).2.Nonempty),
        ∀ j ∈ (mrgState f c B (fun s ↦ R s b) t).2,
          η t b * (marginalReturn f j (mrgState f c B (fun s ↦ R s b) t).1 / c j) ≤
            marginalReturn f (mrgChoice f c B (fun s ↦ R s b) t hX)
              (mrgState f c B (fun s ↦ R s b) t).1 /
              c (mrgChoice f c B (fun s ↦ R s b) t hX)) ∧
      0 < δ ∧ δ < 1 ∧
      azumaCounterexampleMeasure.real {b : Bool |
        (1 - Real.exp (-1 / weakSubmodularityConst f *
          (μ - maxCost c / B *
            Real.sqrt ((budgetCardBound c B : ℝ) / 2 * Real.log (1 / δ))))) /
          (2 * weakSubmodularityConst f ^ 2) ≤
          f (mrgRun f c B (fun t ↦ R t b)) / f S_opt} < 1 - δ := by
  let _ : MeasurableSpace (Finset (Fin 32)) := ⊤
  let f : Finset (Fin 32) → ℝ := fun S ↦ ∑ j ∈ S, cexWeight j; let c : Fin 32 → ℝ := fun _ ↦ 1
  have hc16 : (16 : ℕ) ≤ Fintype.card (Fin 32) := by rw [Fintype.card_fin]; omega
  have hpoly : IsPolymatroidFn f := isPolymatroidFn_finsetSum fun j ↦ (cexWeight_bounds j).1
  have hwsc : weakSubmodularityConst f = 1 :=
    weakSubmodularityConst_eq_one_of_isSubmodular hpoly.submodular hpoly.monotone
      ⟨∅, ⟨16, by omega⟩,
      Finset.notMem_empty _, by rw [marginalReturn_finsetSum_of_notMem cexWeight
        (Finset.notMem_empty _), cexWeight_of_high (by simp [cexHigh])]; norm_num⟩
  have htr := const_pool_traj (fun j ↦ (cexWeight_bounds j).2) card_cexSets.1.symm hc16
    (fun _ hj ↦ cexWeight_of_high hj) (B := 16) (R := fun s ↦ cexPool s true)
    (fun t ht ↦ by dsimp [cexPool]; split_ifs <;> rfl)
  let S_traj : ℕ → Bool → Finset (Fin 32) := fun t b ↦ (mrgState f c 16 (fun s ↦ cexPool s b) t).1
  have hS : ∀ t, Measurable (S_traj t) := fun _ ↦ measurable_of_finite _
  let ℱ := processFiltration S_traj hS
  have hℱ0 : ℱ 0 = ⊥ := by
    rw [processFiltration_zero]; refine le_antisymm ?_ bot_le; rintro s ⟨u, -, rfl⟩
    rw [show S_traj 0 = fun _ ↦ ∅ by ext b; simp [S_traj]]
    by_cases hmem : (∅ : Finset (Fin 32)) ∈ u
    · rw [show (fun _ : Bool ↦ (∅ : Finset (Fin 32))) ⁻¹' u = Set.univ by ext b; simp [hmem]]
      exact @MeasurableSet.univ Bool ⊥
    · rw [show (fun _ : Bool ↦ (∅ : Finset (Fin 32))) ⁻¹' u = ∅ by ext b; simp [hmem]]
      exact @MeasurableSet.empty Bool ⊥
  have h1le : 1 ≤ Fintype.card (Fin 32) := by omega
  have hS1_eq : ∀ b, S_traj 1 b = mrgPrefixSet f c 16 (fun s ↦ cexPool s b) 1 := fun b ↦
    mrgState_fst_eq_mrgPrefixSet_of_sum_le f (fun _ ↦ zero_le_one) _ h1le (by
      rw [← (card_and_setCost_mrgPrefixSet _ _ _ _ h1le).2, setCost_const_one,
        (card_and_setCost_mrgPrefixSet _ _ _ _ h1le).1]; norm_num)
  have hS1_false : S_traj 1 false = {0} := (hS1_eq false).trans cex_false_props.1
  have hS1_true_ne : S_traj 1 true ≠ {0} := fun heq ↦
    (by simp [cexHigh] : (0 : Fin 32) ∉ cexHigh)
      ((monotone_mrgPrefixSet f c 16 _ (by omega : 1 ≤ 16)).trans htr.1.le
        ((hS1_eq true).symm.trans heq ▸ Finset.mem_singleton_self 0))
  have hadp : StronglyAdapted ℱ cexEta := fun n ↦ by
    cases n with
    | zero => exact stronglyMeasurable_const
    | succ k =>
      rw [show cexEta (k + 1) =
        (fun A : Finset (Fin 32) ↦ if A = {0} then (1 / 20 : ℝ) else 19 / 20) ∘ S_traj 1 by
          ext b; cases b <;> simp [cexEta, hS1_false, hS1_true_ne]]
      exact (measurable_of_finite _).stronglyMeasurable.comp_measurable
        (measurable_of_le_processFiltration hS (by omega : 1 ≤ k + 1))
  have hmart : Martingale cexEta ℱ azumaCounterexampleMeasure :=
    martingale_of_condExp_sub_eq_zero_nat hadp
      (fun _ ↦ by rw [azumaCounterexampleMeasure_def]; exact integrable_bernoulliMeasure _ _ _ _)
      fun k ↦ by
        cases k with
        | zero =>
          change azumaCounterexampleMeasure[cexEta 1 - cexEta 0 | ℱ 0] =ᵐ[
            azumaCounterexampleMeasure] 0
          rw [hℱ0, condExp_bot]; refine ae_of_all _ fun _ ↦ ?_
          rw [azumaCounterexampleMeasure_def, integral_bernoulliMeasure]; norm_num [cexEta]
        | succ m =>
          change azumaCounterexampleMeasure[cexEta (m + 2) - cexEta (m + 1) | ℱ (m + 1)] =ᵐ[
            azumaCounterexampleMeasure] 0
          rw [show cexEta (m + 2) - cexEta (m + 1) = 0 by ext b; simp [cexEta], condExp_zero]
  have hη_le_eff : ∀ t b, cexEta t b ≤ mrgStepEff f c 16 (fun s ↦ cexPool s b) t := fun t b ↦ by
    by_cases ht16 : 16 ≤ t
    · have hRt : cexPool t b = Finset.univ := by
        dsimp [cexPool]
        rw [ite_eq_right_iff.mpr fun _ ↦ by omega, ite_eq_right_iff.mpr fun _ ↦ by omega]
      rw [mrgStepEff_def]; dsimp only; split_ifs with hX hpos
      · have heq : marginalReturn f (mrgChoice f c 16 (fun s ↦ cexPool s b) t hX)
              (mrgState f c 16 (fun s ↦ cexPool s b) t).1 /
              c (mrgChoice f c 16 (fun s ↦ cexPool s b) t hX) =
            (mrgState f c 16 (fun s ↦ cexPool s b) t).2.sup' hX
              (fun j ↦ marginalReturn f j (mrgState f c 16 (fun s ↦ cexPool s b) t).1 / c j) := by
          rw [mrgChoice_def, mrgStepElem_div_eq_sup']; simp [hRt, mrgPool_univ]
        change cexEta t b ≤ (marginalReturn f _ _ / _) / _
        rw [heq, div_self hpos.ne']; cases t <;> cases b <;> norm_num [cexEta]
      · cases t <;> cases b <;> norm_num [cexEta]
      · cases t <;> cases b <;> norm_num [cexEta]
    · push Not at ht16; cases b; · exact cex_false_props.2.2 t ht16
      rw [htr.2 t ht16]; cases t <;> norm_num [cexEta]
  have hf_high : f cexHigh = 16 := by
    dsimp [f]; rw [Finset.sum_congr rfl fun j hj ↦ cexWeight_of_high hj, Finset.sum_const,
      card_cexSets.1]; norm_num
  have hsup1 : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 32 ↦ f {j}) ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by simpa [f] using (cexWeight_bounds j).2
  have hrun_true : f (mrgRun f c 16 (fun t ↦ cexPool t true)) = 16 := by
    rw [mrgRun_val_eq_max f (fun _ ↦ by norm_num) _,
      ((unitCost_mrgLoopSet_and_stop f hc16 (by norm_num) _).1).trans htr.1, hf_high]
    exact max_eq_left (hsup1.trans (by norm_num))
  have hrun_false_le : f (mrgRun f c 16 (fun t ↦ cexPool t false)) ≤ 5 / 4 := by
    rw [mrgRun_val_eq_max f (fun _ ↦ by norm_num) _,
      (unitCost_mrgLoopSet_and_stop f hc16 (by norm_num) _).1]
    exact max_le cex_false_props.2.1 (hsup1.trans (by norm_num))
  have hcmax : maxCost c = 1 :=
    le_antisymm (maxCost_le fun _ ↦ le_rfl) (by simpa using le_maxCost c (0 : Fin 32))
  have hU : budgetCardBound c 16 = 16 := by
    rw [budgetCardBound_const_one (by rw [Fintype.card_fin]; norm_num)]; norm_num
  let rhs := (1 - Real.exp (-1 / weakSubmodularityConst f *
      ((1 / 2 : ℝ) - maxCost c / 16 *
        Real.sqrt ((budgetCardBound c 16 : ℝ) / 2 * Real.log (1 / (1 / 4 : ℝ)))))) /
      (2 * weakSubmodularityConst f ^ 2)
  have hrhs_ge : (1 / 10 : ℝ) ≤ rhs := by
    dsimp only [rhs]; rw [hwsc, hcmax, hU]
    have hlog4 : Real.log (1 / (1 / 4 : ℝ)) ≤ 2 := by
      rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsqrt : Real.sqrt (((16 : ℕ) : ℝ) / 2 * Real.log (1 / (1 / 4 : ℝ))) ≤ 4 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by push_cast; linarith⟩
    have hexp_neg : Real.exp (-1 / 4) ≤ 4 / 5 := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have hexp_bd := (Real.exp_le_exp.mpr (by linarith :
      -1 / 1 * ((1 / 2 : ℝ) - 1 / 16 *
        Real.sqrt (((16 : ℕ) : ℝ) / 2 * Real.log (1 / (1 / 4 : ℝ)))) ≤ -1 / 4)).trans hexp_neg
    linarith
  have hrhs_le_one : rhs ≤ 1 := by
    dsimp only [rhs]; rw [hwsc]; nlinarith [Real.exp_pos (-1 / 1 * ((1 / 2 : ℝ) - maxCost c / 16 *
      Real.sqrt ((budgetCardBound c 16 : ℝ) / 2 * Real.log (1 / (1 / 4 : ℝ)))))]
  have hevent : {b : Bool | rhs ≤ f (mrgRun f c 16 (fun t ↦ cexPool t b)) / f cexHigh} = {true} :=
    by
      ext b; cases b
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
        rw [hf_high]; linarith
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
        rw [hrun_true, hf_high, div_self (by norm_num)]; exact hrhs_le_one
  refine ⟨f, c, 16, 1 / 2, 1 / 4, cexHigh, cexPool, cexEta, fun _ ↦ 9 / 20, hS,
    hpoly, hwsc, fun _ ↦ rfl, rfl, by rw [setCost_const_one, card_cexSets.1]; norm_num,
    by rw [hf_high]; norm_num, fun S hSc ↦ ?_,
    isStepEffMartingale_iff.mpr ⟨fun t b ↦ by cases t <;> cases b <;> norm_num [cexEta], hmart⟩,
    rfl, by norm_num,
    fun t ↦ by
      rw [azumaCounterexampleMeasure_def, integral_bernoulliMeasure]
      cases t <;> norm_num [cexEta],
    fun t b ↦ by cases t <;> cases b <;> norm_num [cexEta],
    fun t b hX j hj ↦ ?_, by norm_num, by norm_num, ?_⟩
  · rw [setCost_const_one] at hSc; rw [hf_high]
    exact (Finset.sum_le_sum fun j _ ↦ (cexWeight_bounds j).2).trans (by simpa using hSc)
  · exact (mul_le_mul_of_nonneg_right (hη_le_eff t b)
      (div_nonneg (hpoly.marginalReturn_nonneg _ _) zero_le_one)).trans
      (mrgStepEff_mul_div_le hpoly.monotone (fun _ ↦ zero_lt_one) 16 _ hX hj)
  · change azumaCounterexampleMeasure.real
      {b : Bool | rhs ≤ f (mrgRun f c 16 (fun t ↦ cexPool t b)) / f cexHigh} < 1 - 1 / 4
    rw [hevent, azumaCounterexampleMeasure_def,
      bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _)
        (by simp) (by simp)]; norm_num
end MartingaleCounterexample

section IntendedDomainWitness
private noncomputable def witWeight (j : Fin 2) : ℝ := if j = 0 then 1 else 1 / 2
private def witPool (_ : ℕ) (b : Bool) : Finset (Fin 2) := if b then {0} else {1}

/-- **Non-degenerate intended-domain witness for `measureReal_mrgRun_approx_ge`**: on `Fin 2` with
budget `B = 1`, proper random candidate subsampling `(R t ω).card = 1 < 2`, genuinely fluctuating
step efficiency (`mrgStepEff 0 true ≠ mrgStepEff 0 false`), and genuinely fluctuating inner-loop
utility (`f (mrgLoopSet ... true) ≠ f (mrgLoopSet ... false)`), all hypotheses of
`measureReal_mrgRun_approx_ge` hold simultaneously with a strictly positive high-probability
approximation bound (`0 < rhs`). -/
theorem exists_nontrivial_mrgRun_high_prob_witness :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (f : Finset (Fin 2) → ℝ) (c : Fin 2 → ℝ) (B μ δ : ℝ) (S_opt : Finset (Fin 2))
      (R : ℕ → Bool → Finset (Fin 2)),
      IsProbabilityMeasure P ∧ IsWeakSubmodular f ∧ f ∅ = 0 ∧ 1 ≤ weakSubmodularityConst f ∧
      (∀ j, 0 < c j) ∧ (∀ j, c j ≤ B) ∧ 0 < B ∧ IsAdaptedPoolSeq ℱ R ∧
      (∀ t ω, (R t ω).card = 1) ∧
      mrgStepEff f c B (fun s ↦ R s true) 0 ≠ mrgStepEff f c B (fun s ↦ R s false) 0 ∧
      f (mrgLoopSet f c B (fun s ↦ R s true)) ≠ f (mrgLoopSet f c B (fun s ↦ R s false)) ∧
      μ ∈ Set.Icc 0 1 ∧
      (∀ t < Fintype.card (Fin 2), ∀ᵐ ω ∂P,
        t < mrgBudgetStop f c B (fun s ↦ R s ω) →
          0 ≤ P[fun ω' ↦ mrgStepCost f c B (fun s ↦ R s ω') t *
            (mrgStepEff f c B (fun s ↦ R s ω') t - μ) | ℱ t] ω) ∧
      0 < δ ∧ δ < 1 ∧ setCost c S_opt ≤ B ∧ 0 < f S_opt ∧
      0 < (1 - Real.exp (-1 / weakSubmodularityConst f *
        (μ - maxCost c / B *
          Real.sqrt ((budgetCardBound c B : ℝ) / 2 * Real.log (1 / δ))))) /
        (2 * weakSubmodularityConst f ^ 2) ∧
      1 - δ ≤ P.real {ω |
        (1 - Real.exp (-1 / weakSubmodularityConst f *
          (μ - maxCost c / B *
            Real.sqrt ((budgetCardBound c B : ℝ) / 2 * Real.log (1 / δ))))) /
          (2 * weakSubmodularityConst f ^ 2) ≤
          f (mrgRun f c B (fun t ↦ R t ω)) / f S_opt} := by
  let P : Measure Bool := azumaCounterexampleMeasure
  let ℱ := processFiltration azumaCounterexampleObs measurable_azumaCounterexampleObs
  let f : Finset (Fin 2) → ℝ := fun S ↦ ∑ j ∈ S, witWeight j; let c : Fin 2 → ℝ := fun _ ↦ 1
  have hw_bds : ∀ j : Fin 2, 0 ≤ witWeight j ∧ witWeight j ≤ 1 := fun j ↦ by
    dsimp [witWeight]; split_ifs <;> constructor <;> norm_num
  have hc1 : (1 : ℕ) ≤ Fintype.card (Fin 2) := by decide
  have ht0 : 0 < Fintype.card (Fin 2) := by decide
  have hpoly : IsPolymatroidFn f := isPolymatroidFn_finsetSum fun j ↦ (hw_bds j).1
  have hwsc : weakSubmodularityConst f = 1 :=
    weakSubmodularityConst_eq_one_of_isSubmodular hpoly.submodular hpoly.monotone
      ⟨∅, 0, Finset.notMem_empty _, by
      rw [marginalReturn_finsetSum_of_notMem witWeight (Finset.notMem_empty _)]
      norm_num [witWeight]⟩
  have hR_adp : IsAdaptedPoolSeq ℱ witPool := fun t s ↦ by
    rw [show {b : Bool | witPool t b = s} = azumaCounterexampleObs 1 ⁻¹' {b | witPool t b = s} by
      ext b; simp]
    exact measurable_of_le_processFiltration measurable_azumaCounterexampleObs
      (by omega : 1 ≤ t + 1) MeasurableSet.of_discrete
  have hst_t := modular_unit_mrgStep (w := witWeight) (B := 1) (R := fun s ↦ witPool s true)
    (v := 1) (fun j ↦ (hw_bds j).2) ht0 (by simp [witPool])
    (fun j hj ↦ by rw [Finset.mem_singleton.mp (Finset.mem_sdiff.mp hj).1]; simp [witWeight])
    ⟨0, by simp, by simp [witWeight]⟩
  have hst_f := modular_unit_mrgStep (w := witWeight) (B := 1) (R := fun s ↦ witPool s false)
    (v := 1 / 2) (fun j ↦ (hw_bds j).2) ht0 (by simp [witPool])
    (fun j hj ↦ by rw [Finset.mem_singleton.mp (Finset.mem_sdiff.mp hj).1]; simp [witWeight])
    ⟨0, by simp, by simp [witWeight]⟩
  have hdrift_eff : ∀ t < Fintype.card (Fin 2), ∀ᵐ b ∂P,
      t < mrgBudgetStop f c 1 (fun s ↦ witPool s b) →
        (3 / 4 : ℝ) ≤ P[fun b' ↦ mrgStepEff f c 1 (fun s ↦ witPool s b') t | ℱ t] b := fun t _ ↦ by
    rcases eq_or_ne t 0 with rfl | hne
    · rw [show (fun b' ↦ mrgStepEff f c 1 (fun s ↦ witPool s b') 0) =
          fun b' : Bool ↦ if b' then (1 : ℝ) else 1 / 2 by
            ext b'; cases b'; exacts [hst_f.2, hst_t.2],
        show ℱ 0 = ⊥ from processFiltration_azumaCounterexampleObs_zero, condExp_bot]
      refine ae_of_all _ fun _ _ ↦ ?_
      dsimp [P]; rw [azumaCounterexampleMeasure_def, integral_bernoulliMeasure]; norm_num
    · exact ae_of_all _ fun b hlt ↦ absurd hlt
        (by rw [(unitCost_mrgLoopSet_and_stop f hc1 (by norm_num) _).2]; omega)
  have hloop_ne : f (mrgLoopSet f c 1 (fun s ↦ witPool s true)) ≠
      f (mrgLoopSet f c 1 (fun s ↦ witPool s false)) := by
    rw [(unitCost_mrgLoopSet_and_stop f hc1 (by norm_num) _).1,
      (unitCost_mrgLoopSet_and_stop f hc1 (by norm_num) _).1,
      mrgPrefixSet_succ_of_nonempty f c 1 _ ((mrgState_snd_nonempty_iff f c 1 _ 0).mpr ht0),
      mrgPrefixSet_succ_of_nonempty f c 1 _ ((mrgState_snd_nonempty_iff f c 1 _ 0).mpr ht0),
      mrgPrefixSet_zero, mrgPrefixSet_zero,
      Finset.mem_singleton.mp (Finset.mem_sdiff.mp hst_t.1).1,
      Finset.mem_singleton.mp (Finset.mem_sdiff.mp hst_f.1).1]; norm_num [f, witWeight]
  have hμ : (3 / 4 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hmain := measureReal_mrgRun_approx_ge_of_const_cost (P := P)
    (IsWeakSubmodular.of_isPolymatroidFn hpoly) hpoly.map_empty hwsc.ge zero_lt_one le_rfl
    hR_adp hμ hdrift_eff
    (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1)
    (by simp [c] : setCost c {0} ≤ 1) (by norm_num [f, witWeight])
  have hrhs_pos : 0 < (1 - Real.exp (-1 / weakSubmodularityConst f *
      ((3 / 4 : ℝ) - maxCost c / 1 *
        Real.sqrt ((budgetCardBound c 1 : ℝ) / 2 * Real.log (1 / (9 / 10 : ℝ)))))) /
      (2 * weakSubmodularityConst f ^ 2) := by
    rw [hwsc, show maxCost c = 1 from le_antisymm (maxCost_le fun _ ↦ le_rfl)
      (by simpa using le_maxCost c (0 : Fin 2)),
      show budgetCardBound c 1 = 1 by
        rw [budgetCardBound_const_one (by rw [Fintype.card_fin]; norm_num)]; norm_num]
    have hlog : Real.log (1 / (9 / 10 : ℝ)) ≤ 1 / 9 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
      rw [show (1 / (9 / 10 : ℝ)) = 10 / 9 by norm_num]; linarith
    have hsqrt : Real.sqrt (((1 : ℕ) : ℝ) / 2 * Real.log (1 / (9 / 10 : ℝ))) ≤ 1 / 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by push_cast; linarith⟩
    have hexp_lt : Real.exp (-1 / 1 * ((3 / 4 : ℝ) - 1 / 1 *
        Real.sqrt (((1 : ℕ) : ℝ) / 2 * Real.log (1 / (9 / 10 : ℝ))))) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    exact div_pos (by linarith) (by norm_num)
  let ηt : ℕ → Bool → ℝ := fun t b' ↦ mrgStepEff f c 1 (fun s ↦ witPool s b') t
  have hdrift_full : ∀ t < Fintype.card (Fin 2), ∀ᵐ b ∂P,
      t < mrgBudgetStop f c 1 (fun s ↦ witPool s b) →
        0 ≤ P[fun b' ↦ mrgStepCost f c 1 (fun s ↦ witPool s b') t *
          (ηt t b' - 3 / 4) | ℱ t] b := fun t ht ↦ by
    have hη_int : Integrable (ηt t) P := by
      dsimp [P]; rw [azumaCounterexampleMeasure_def]; exact integrable_bernoulliMeasure _ _ _ _
    rw [show (fun b' ↦ mrgStepCost f c 1 (fun s ↦ witPool s b') t * (ηt t b' - 3 / 4)) =
        fun b' ↦ ηt t b' - 3 / 4 from funext fun b' ↦ by
      rw [mrgStepCost_of_nonempty f c 1 _ ((mrgState_snd_nonempty_iff f c 1 _ t).mpr ht), one_mul]]
    filter_upwards [condExp_sub hη_int (integrable_const (3 / 4 : ℝ)) (ℱ t),
      hdrift_eff t ht] with b hb hd hlt
    change 0 ≤ P[ηt t - fun _ ↦ 3 / 4 | ℱ t] b
    rw [hb, Pi.sub_apply, condExp_const (ℱ.le t)]; linarith [hd hlt]
  exact ⟨P, ℱ, f, c, 1, 3 / 4, 9 / 10, {0}, witPool, inferInstance,
    IsWeakSubmodular.of_isPolymatroidFn hpoly, hpoly.map_empty, hwsc.ge, fun _ ↦ zero_lt_one,
    fun _ ↦ le_rfl, zero_lt_one, hR_adp, fun _ b ↦ by cases b <;> rfl,
    by rw [hst_t.2, hst_f.2]; norm_num, hloop_ne, hμ, hdrift_full,
    by norm_num, by norm_num, by simp [c], by norm_num [f, witWeight], hrhs_pos, hmain.2⟩
end IntendedDomainWitness

end Papers.arxiv_2404_03740

end
