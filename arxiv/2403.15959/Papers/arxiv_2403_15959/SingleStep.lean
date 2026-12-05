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

public import PaperLib.Probability.Concentration.Bentkus
public import Papers.arxiv_2403_15959.Formulation
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Single-Step Statistical Risk Calibration and Multi-Risk Control

Formalizes Learn-then-Test statistical risk calibration, fixed-sequence family-wise error rate
control, conformal nonconformity reduction, and single-step single-risk and multi-risk calibration
(`subtex/approach.tex`, lines 25–142) of `arXiv:2403.15959v1` under standard Lean axioms.

## Main declarations
- `populationRisk`, `empiricalRisk`, `rcipHBPValue`, `measureReal_rcipHBPValue_le`,
  `maxRiskPValue`, `pairRiskPValue`, `measureReal_maxRiskPValue_le`,
  `measureReal_pairRiskPValue_le`
- `fixedSequenceSet`, `gridFixedSequenceSet`, `bonferroniSet`, `fwer_fixedSequenceSet`,
  `ltt_singleRisk_fwer`, `ltt_multiRisk_fwer`, `ltt_pairRisk_fwer`
- `miscoverageEvent`, `miscoverageLoss`, `miscoverageRisk`, `actionNonconformityScore`,
  `mem_predictedActionSet_iff_nonconformityScore_le`, `deploymentFailureProb_le_miscoverageRisk`
- `helpEvent`, `helpLoss`, `helpRisk`, `IsHumanHelpTriggered`,
  `isHumanHelpTriggered_rcipDeploy_iff`
- `singleStep_singleRisk_control`, `singleStep_singleRisk_selector_control`,
  `singleStep_singleRisk_grid_control`, `singleStep_multiRisk_control`,
  `singleStep_multiRisk_selector_control`, `singleStep_multiRisk_witness`

## Source correspondence
- `\label{eqn: risk_definition_expectation}`, `\label{eqn: HB_pval}`
  (`subtex/approach.tex:34-70`): `populationRisk`, `empiricalRisk`, `rcipHBPValue`.
- `\label{eqn: lambda_fixed_sequence}`, `\label{eqn: max_p_val}`
  (`subtex/approach.tex:74-95, 132-135`): `fixedSequenceSet`, `gridFixedSequenceSet`,
  `bonferroniSet`, `fwer_fixedSequenceSet`, `ltt_singleRisk_fwer`, `ltt_multiRisk_fwer`.
- `\label{eqn: risk}`, Remark (`subtex/approach.tex:44-50`), and
  Propositions (`subtex/approach.tex:114-142`): `miscoverageRisk`, `actionNonconformityScore`,
  `helpRisk`, `singleStep_singleRisk_control`, `singleStep_multiRisk_control`.

## Formalization Notes
- `\label{eqn: HB_pval}` (`subtex/approach.tex:68`): lower-tail Hoeffding branch uses
  `min(\hat R^j, \alpha)` rather than `max(\hat R^j, \alpha)` (`rcipHBPValue`).
- `\label{eqn: lambda_fixed_sequence}` (`subtex/approach.tex:75-85`): fixed-sequence testing stops
  at the first non-rejection on each branch `j ∈ J` (`fixedSequenceSet`). See
  `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2403_15959
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-! ### Sample-Generic Learn-then-Test Calibration Engine -/
section CalibrationEngine
variable {Sample : Type*}
section PopulationRisk
variable [MeasurableSpace Sample]
/-- Expected loss `∫ s, loss s ∂D` of a bounded loss function under scenario measure `D`. -/
noncomputable def populationRisk (D : Measure Sample) (loss : Sample → ℝ) : ℝ := ∫ s, loss s ∂D
lemma populationRisk_def (D : Measure Sample) (loss : Sample → ℝ) :
    populationRisk D loss = ∫ s, loss s ∂D := by rfl
lemma populationRisk_nonneg {D : Measure Sample} {loss : Sample → ℝ} (h : ∀ s, 0 ≤ loss s) :
    0 ≤ populationRisk D loss := integral_nonneg h
lemma populationRisk_le_one {D : Measure Sample} [IsProbabilityMeasure D] {loss : Sample → ℝ}
    (hMeas : Measurable loss) (hBdd : ∀ s, loss s ∈ Set.Icc (0 : ℝ) 1) :
    populationRisk D loss ≤ 1 :=
  (integral_mono (Integrable.of_mem_Icc 0 1 hMeas.aemeasurable (Filter.Eventually.of_forall hBdd))
    (integrable_const 1) fun s ↦ (hBdd s).2).trans_eq (by simp)
lemma populationRisk_indicator_eq_measureReal (D : Measure Sample) {E : Set Sample}
    (hE : MeasurableSet E) : populationRisk D (E.indicator fun _ ↦ (1 : ℝ)) = D.real E := by
  rw [populationRisk_def, integral_indicator hE]; simp [Measure.real]
end PopulationRisk
/-- Empirical sample-mean loss over `M` calibration draws `cal : Fin M → Sample`. -/
noncomputable def empiricalRisk {M : ℕ} (loss : Sample → ℝ) (cal : Fin M → Sample) : ℝ :=
  (∑ i : Fin M, loss (cal i)) / (M : ℝ)
lemma empiricalRisk_def {M : ℕ} (loss : Sample → ℝ) (cal : Fin M → Sample) :
    empiricalRisk loss cal = (∑ i : Fin M, loss (cal i)) / (M : ℝ) := by rfl
lemma empiricalRisk_nonneg {M : ℕ} {loss : Sample → ℝ} (h : ∀ s, 0 ≤ loss s)
    (cal : Fin M → Sample) : 0 ≤ empiricalRisk loss cal :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ h (cal i)) (Nat.cast_nonneg M)
lemma empiricalRisk_le_one {M : ℕ} (hM : 0 < M) {loss : Sample → ℝ} (h : ∀ s, loss s ≤ 1)
    (cal : Fin M → Sample) : empiricalRisk loss cal ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr hM)).mpr
    ((Finset.sum_le_sum fun i _ ↦ h (cal i)).trans_eq (by simp))
lemma measurable_empiricalRisk [MeasurableSpace Sample] {M : ℕ} {loss : Sample → ℝ}
    (hMeas : Measurable loss) : Measurable (empiricalRisk (M := M) loss) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦ hMeas.comp (measurable_pi_apply i)).div_const _
/-- Repaired Hoeffding–Bentkus calibration `p`-value evaluated at `empiricalRisk loss cal`. -/
noncomputable def rcipHBPValue {M : ℕ} (loss : Sample → ℝ) (α : unitInterval)
    (cal : Fin M → Sample) : ℝ := hoeffdingBentkusPValue (empiricalRisk loss cal) α M
lemma rcipHBPValue_def {M : ℕ} (loss : Sample → ℝ) (α : unitInterval) (cal : Fin M → Sample) :
    rcipHBPValue loss α cal = hoeffdingBentkusPValue (empiricalRisk loss cal) α M := by rfl
lemma rcipHBPValue_nonneg {M : ℕ} (loss : Sample → ℝ) (α : unitInterval)
    (cal : Fin M → Sample) : 0 ≤ rcipHBPValue loss α cal :=
  hoeffdingBentkusPValue_nonneg (empiricalRisk loss cal) α M
lemma rcipHBPValue_eq_zero_eval {M : ℕ} {loss : Sample → ℝ} (α : unitInterval)
    {cal : Fin M → Sample} (h0 : empiricalRisk loss cal = 0) :
    rcipHBPValue loss α cal = (1 - (α : ℝ)) ^ M := by
  rw [rcipHBPValue_def, h0, hoeffdingBentkusPValue_zero_left]
lemma measurable_rcipHBPValue [MeasurableSpace Sample] {M : ℕ} {loss : Sample → ℝ}
    (hMeas : Measurable loss) (α : unitInterval) : Measurable (rcipHBPValue (M := M) loss α) :=
  (measurable_hoeffdingBentkusPValue α M).comp (measurable_empiricalRisk hMeas)
/-- Finite-sample super-uniformity of `rcipHBPValue` under `D^M` when `α ≤ populationRisk`. -/
theorem measureReal_rcipHBPValue_le [MeasurableSpace Sample] (D : Measure Sample)
    [IsProbabilityMeasure D] {M : ℕ} (hM : 0 < M) {loss : Sample → ℝ} (hMeas : Measurable loss)
    (hBdd : ∀ s, loss s ∈ Set.Icc (0 : ℝ) 1) {α : unitInterval}
    (hNull : (α : ℝ) ≤ populationRisk D loss) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (Measure.pi fun _ : Fin M ↦ D).real {cal | rcipHBPValue loss α cal ≤ u} ≤ u := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let X : Fin M → (Fin M → Sample) → ℝ := fun i cal ↦ loss (cal i)
  have hIndep : iIndepFun X (Measure.pi fun _ : Fin M ↦ D) :=
    iIndepFun_pi fun _ ↦ hMeas.aemeasurable
  have hEval : ∀ i : Fin M,
      ∫ cal, X i cal ∂(Measure.pi fun _ : Fin M ↦ D) = populationRisk D loss := fun i ↦
    (integral_map (measurable_pi_apply i).aemeasurable hMeas.aestronglyMeasurable).symm.trans
      (by rw [(measurePreserving_eval (fun _ : Fin M ↦ D) i).map_eq, populationRisk_def])
  have hMean : ((Finset.univ : Finset (Fin M)).card : ℝ) * (α : ℝ) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin M)), ∫ cal, X i cal ∂(Measure.pi fun _ : Fin M ↦ D) := by
    simp only [Finset.card_univ, Fintype.card_fin, hEval, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hNull (Nat.cast_nonneg M)
  simpa [rcipHBPValue_def, empiricalRisk_def, X, Finset.card_univ, Fintype.card_fin] using
    hIndep.measureReal_hoeffdingBentkusPValue_le Finset.univ_nonempty
      (fun i _ ↦ (hMeas.comp (measurable_pi_apply i)).aemeasurable)
      (fun i _ ↦ Filter.Eventually.of_forall fun cal ↦ hBdd (cal i)) hMean hu0 hu1
/-- Combined worst-case `p`-value `K.sup' hK p` across a nonempty finite family of risks `K`. -/
noncomputable def maxRiskPValue {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (p : ι → ℝ) : ℝ :=
  K.sup' hK p
lemma maxRiskPValue_def {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (p : ι → ℝ) :
    maxRiskPValue K hK p = K.sup' hK p := by rfl
lemma le_maxRiskPValue {ι : Type*} {K : Finset ι} (hK : K.Nonempty) (p : ι → ℝ) {k : ι}
    (hk : k ∈ K) : p k ≤ maxRiskPValue K hK p := K.le_sup' p hk
@[simp] lemma maxRiskPValue_le_iff {ι : Type*} {K : Finset ι} (hK : K.Nonempty) {p : ι → ℝ}
    {u : ℝ} : maxRiskPValue K hK p ≤ u ↔ ∀ k ∈ K, p k ≤ u := Finset.sup'_le_iff hK p
lemma measurable_maxRiskPValue {Ω ι : Type*} [MeasurableSpace Ω] (K : Finset ι) (hK : K.Nonempty)
    {p : ι → Ω → ℝ} (hp : ∀ k ∈ K, Measurable (p k)) :
    Measurable (fun ω ↦ maxRiskPValue K hK (fun k ↦ p k ω)) := by
  induction K using Finset.cons_induction with
  | empty => exact absurd hK Finset.not_nonempty_empty
  | cons a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [maxRiskPValue_def] using hp a (Finset.mem_singleton_self a)
    · simp_rw [maxRiskPValue_def, Finset.sup'_cons hs]
      exact (hp a (Finset.mem_cons_self a s)).max
        (ih hs fun k hk ↦ hp k (Finset.mem_cons_of_mem hk))
/-- Pairwise maximum `p`-value `max p₁ p₂` for simultaneous two-risk control. -/
noncomputable def pairRiskPValue (p₁ p₂ : ℝ) : ℝ := max p₁ p₂
lemma pairRiskPValue_def (p₁ p₂ : ℝ) : pairRiskPValue p₁ p₂ = max p₁ p₂ := by rfl
@[simp] lemma pairRiskPValue_le_iff {p₁ p₂ u : ℝ} :
    pairRiskPValue p₁ p₂ ≤ u ↔ p₁ ≤ u ∧ p₂ ≤ u := max_le_iff
lemma le_pairRiskPValue_left (p₁ p₂ : ℝ) : p₁ ≤ pairRiskPValue p₁ p₂ := le_max_left p₁ p₂
lemma le_pairRiskPValue_right (p₁ p₂ : ℝ) : p₂ ≤ pairRiskPValue p₁ p₂ := le_max_right p₁ p₂
lemma measurable_pairRiskPValue {Ω : Type*} [MeasurableSpace Ω] {p₁ p₂ : Ω → ℝ}
    (hp₁ : Measurable p₁) (hp₂ : Measurable p₂) :
    Measurable (fun ω ↦ pairRiskPValue (p₁ ω) (p₂ ω)) := hp₁.max hp₂
/-- Super-uniformity of `maxRiskPValue` over `D^M` when at least one risk in `K` violates `α`. -/
theorem measureReal_maxRiskPValue_le [MeasurableSpace Sample] (D : Measure Sample)
    [IsProbabilityMeasure D] {M : ℕ} (hM : 0 < M) {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    {loss : ι → Sample → ℝ} (hMeas : ∀ k ∈ K, Measurable (loss k))
    (hBdd : ∀ k ∈ K, ∀ s, loss k s ∈ Set.Icc (0 : ℝ) 1) {α : ι → unitInterval}
    (hNull : ∃ k ∈ K, (α k : ℝ) ≤ populationRisk D (loss k)) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (Measure.pi fun _ : Fin M ↦ D).real
      {cal | maxRiskPValue K hK (fun k ↦ rcipHBPValue (loss k) (α k) cal) ≤ u} ≤ u := by
  obtain ⟨k, hk, hαk⟩ := hNull
  exact (measureReal_mono fun _ hcal ↦ (maxRiskPValue_le_iff hK).mp hcal k hk).trans
    (measureReal_rcipHBPValue_le D hM (hMeas k hk) (hBdd k hk) hαk hu0 hu1)
/-- Super-uniformity of `pairRiskPValue` over `D^M` whenever either risk exceeds its target. -/
theorem measureReal_pairRiskPValue_le [MeasurableSpace Sample] (D : Measure Sample)
    [IsProbabilityMeasure D] {M : ℕ} (hM : 0 < M) {loss₁ loss₂ : Sample → ℝ}
    (hMeas₁ : Measurable loss₁) (hMeas₂ : Measurable loss₂)
    (hBdd₁ : ∀ s, loss₁ s ∈ Set.Icc (0 : ℝ) 1) (hBdd₂ : ∀ s, loss₂ s ∈ Set.Icc (0 : ℝ) 1)
    {α₁ α₂ : unitInterval}
    (hNull : (α₁ : ℝ) ≤ populationRisk D loss₁ ∨ (α₂ : ℝ) ≤ populationRisk D loss₂)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (Measure.pi fun _ : Fin M ↦ D).real
      {cal | pairRiskPValue (rcipHBPValue loss₁ α₁ cal) (rcipHBPValue loss₂ α₂ cal) ≤ u} ≤ u := by
  rcases hNull with h1 | h2
  · exact (measureReal_mono fun _ h ↦ (pairRiskPValue_le_iff.mp h).1).trans
      (measureReal_rcipHBPValue_le D hM hMeas₁ hBdd₁ h1 hu0 hu1)
  · exact (measureReal_mono fun _ h ↦ (pairRiskPValue_le_iff.mp h).2).trans
      (measureReal_rcipHBPValue_le D hM hMeas₂ hBdd₂ h2 hu0 hu1)
/-! #### Fixed-Sequence Multi-Hypothesis Testing -/
/-- Fixed-sequence rejected parameter set across branches `j ∈ J` with first-failure stopping. -/
def fixedSequenceSet {Φ ι : Type*} (J : Finset ι) (branch : ι → List Φ) (pVal : Φ → ℝ)
    (δ : ℝ) : Set Φ := {φ | ∃ j ∈ J, ∃ idx : Fin (branch j).length, (branch j)[idx] = φ ∧
      ∀ m : Fin (branch j).length, m ≤ idx → pVal (branch j)[m] ≤ δ / (J.card : ℝ)}
lemma fixedSequenceSet_def {Φ ι : Type*} (J : Finset ι) (branch : ι → List Φ) (pVal : Φ → ℝ)
    (δ : ℝ) : fixedSequenceSet J branch pVal δ =
      {φ | ∃ j ∈ J, ∃ idx : Fin (branch j).length, (branch j)[idx] = φ ∧
        ∀ m : Fin (branch j).length, m ≤ idx → pVal (branch j)[m] ≤ δ / (J.card : ℝ)} := by rfl
@[simp] lemma mem_fixedSequenceSet_iff {Φ ι : Type*} {J : Finset ι} {branch : ι → List Φ}
    {pVal : Φ → ℝ} {δ : ℝ} {φ : Φ} : φ ∈ fixedSequenceSet J branch pVal δ ↔
      ∃ j ∈ J, ∃ idx : Fin (branch j).length, (branch j)[idx] = φ ∧
        ∀ m : Fin (branch j).length, m ≤ idx → pVal (branch j)[m] ≤ δ / (J.card : ℝ) := by rfl
@[simp] lemma fixedSequenceSet_empty {Φ ι : Type*} (branch : ι → List Φ) (pVal : Φ → ℝ) (δ : ℝ) :
    fixedSequenceSet (∅ : Finset ι) branch pVal δ = ∅ := by ext; simp
lemma finite_fixedSequenceSet {Φ ι : Type*} (J : Finset ι) (branch : ι → List Φ) (pVal : Φ → ℝ)
    (δ : ℝ) : (fixedSequenceSet J branch pVal δ).Finite := by
  classical
  refine (J.finite_toSet.biUnion fun j _ ↦ (branch j).toFinset.finite_toSet).subset ?_
  rintro _ ⟨j, hj, idx, rfl, _⟩
  exact Set.mem_biUnion hj (List.mem_toFinset.mpr (List.getElem_mem idx.2))
/-- Coarse-grid fixed-sequence set growing upward from grid starts `j ∈ J` on `Fin N`. -/
def gridFixedSequenceSet {Φ : Type*} {N : ℕ} (φ : Fin N → Φ) (J : Finset (Fin N)) (pVal : Φ → ℝ)
    (δ : ℝ) : Set Φ := {ψ | ∃ j ∈ J, ∃ l : Fin N, j ≤ l ∧ ψ = φ l ∧
      ∀ m : Fin N, j ≤ m → m ≤ l → pVal (φ m) ≤ δ / (J.card : ℝ)}
lemma gridFixedSequenceSet_def {Φ : Type*} {N : ℕ} (φ : Fin N → Φ) (J : Finset (Fin N))
    (pVal : Φ → ℝ) (δ : ℝ) : gridFixedSequenceSet φ J pVal δ =
      {ψ | ∃ j ∈ J, ∃ l : Fin N, j ≤ l ∧ ψ = φ l ∧
        ∀ m : Fin N, j ≤ m → m ≤ l → pVal (φ m) ≤ δ / (J.card : ℝ)} := by rfl
@[simp] lemma mem_gridFixedSequenceSet_iff {Φ : Type*} {N : ℕ} {φ : Fin N → Φ}
    {J : Finset (Fin N)} {pVal : Φ → ℝ} {δ : ℝ} {ψ : Φ} : ψ ∈ gridFixedSequenceSet φ J pVal δ ↔
      ∃ j ∈ J, ∃ l : Fin N, j ≤ l ∧ ψ = φ l ∧
        ∀ m : Fin N, j ≤ m → m ≤ l → pVal (φ m) ≤ δ / (J.card : ℝ) := by rfl
private lemma pairwise_lt_finRange (N : ℕ) : (List.finRange N).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro a b ha hb hab; simpa [List.getElem_finRange] using hab
/-- `gridFixedSequenceSet` equals `fixedSequenceSet` along upward-filtered grid branches. -/
theorem gridFixedSequenceSet_eq_fixedSequenceSet {Φ : Type*} {N : ℕ} (φ : Fin N → Φ)
    (J : Finset (Fin N)) (pVal : Φ → ℝ) (δ : ℝ) : gridFixedSequenceSet φ J pVal δ =
      fixedSequenceSet J (fun j ↦ ((List.finRange N).filter (j ≤ ·)).map φ) pVal δ := by
  ext ψ; simp only [mem_gridFixedSequenceSet_iff, mem_fixedSequenceSet_iff]
  refine ⟨fun ⟨j, hj, l, hjl, hψ, hall⟩ ↦ ⟨j, hj, ?_⟩, fun ⟨j, hj, idx, hψ, hall⟩ ↦ ⟨j, hj, ?_⟩⟩
  · let L := (List.finRange N).filter (j ≤ ·)
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem
      (List.mem_filter.mpr ⟨List.mem_finRange l, decide_eq_true hjl⟩ : l ∈ L)
    have hmono : StrictMono (fun r : Fin L.length ↦ L[r]) := fun a b hab ↦
      List.pairwise_iff_getElem.mp ((pairwise_lt_finRange N).filter _) a.1 b.1 a.2 b.2 hab
    refine ⟨⟨k, by simpa [L] using hk_lt⟩, by simp [hk_eq, hψ], fun m hm ↦ ?_⟩
    have hm_lt : m.1 < L.length := by simpa [L] using m.2
    have hjm : j ≤ L[m.1] := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hm_lt)).2
    have hmk : (⟨m.1, hm_lt⟩ : Fin L.length) ≤ ⟨k, hk_lt⟩ := Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hm)
    simpa [L] using hall L[m.1] hjm (hk_eq ▸ hmono.monotone hmk)
  · let L := (List.finRange N).filter (j ≤ ·)
    have hlen : idx.1 < L.length := by simpa [L] using idx.2
    let l : Fin N := L[idx.1]
    have hmono : StrictMono (fun r : Fin L.length ↦ L[r]) := fun a b hab ↦
      List.pairwise_iff_getElem.mp ((pairwise_lt_finRange N).filter _) a.1 b.1 a.2 b.2 hab
    refine ⟨l, of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hlen)).2,
      by simpa [L, l] using hψ.symm, fun m hjm hml ↦ ?_⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem
      (List.mem_filter.mpr ⟨List.mem_finRange m, decide_eq_true hjm⟩ : m ∈ L)
    have hkl : (⟨k, hk_lt⟩ : Fin L.length) ≤ ⟨idx.1, hlen⟩ :=
      hmono.le_iff_le.mp (show L[k] ≤ L[idx.1] from hk_eq.symm ▸ hml)
    simpa [L, hk_eq] using
      hall ⟨k, by simpa [L] using hk_lt⟩ (Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp hkl))
/-- Classical Bonferroni single-step threshold set `{φ ∈ Φs | pVal φ ≤ δ / Φs.card}`. -/
def bonferroniSet {Φ : Type*} (Φs : Finset Φ) (pVal : Φ → ℝ) (δ : ℝ) : Set Φ :=
  {φ ∈ (Φs : Set Φ) | pVal φ ≤ δ / (Φs.card : ℝ)}
lemma bonferroniSet_def {Φ : Type*} (Φs : Finset Φ) (pVal : Φ → ℝ) (δ : ℝ) :
    bonferroniSet Φs pVal δ = {φ ∈ (Φs : Set Φ) | pVal φ ≤ δ / (Φs.card : ℝ)} := by rfl
@[simp] lemma mem_bonferroniSet_iff {Φ : Type*} {Φs : Finset Φ} {pVal : Φ → ℝ} {δ : ℝ} {φ : Φ} :
    φ ∈ bonferroniSet Φs pVal δ ↔ φ ∈ Φs ∧ pVal φ ≤ δ / (Φs.card : ℝ) := by rfl
/-- `bonferroniSet` coincides with `fixedSequenceSet` on singleton branches (`|J| = |Φs|`). -/
theorem bonferroniSet_eq_fixedSequenceSet {Φ : Type*} (Φs : Finset Φ) (pVal : Φ → ℝ) (δ : ℝ) :
    bonferroniSet Φs pVal δ = fixedSequenceSet Φs (fun φ ↦ [φ]) pVal δ := by
  ext φ; simp only [mem_bonferroniSet_iff, mem_fixedSequenceSet_iff, List.length_singleton]
  refine ⟨fun ⟨hφ, hp⟩ ↦ ⟨φ, hφ, ⟨0, Nat.zero_lt_one⟩, rfl, fun m _ ↦ Fin.eq_zero m ▸ hp⟩,
    fun ⟨ψ, hψ, idx, heq, hall⟩ ↦ ?_⟩
  rcases Fin.eq_zero idx with rfl; rcases (by simpa using heq : ψ = φ) with rfl
  exact ⟨hψ, hall ⟨0, Nat.zero_lt_one⟩ le_rfl⟩
/-- Family-wise error rate control for `fixedSequenceSet` under super-uniform null `p`-values. -/
theorem fwer_fixedSequenceSet {Ω Φ ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (J : Finset ι) (branch : ι → List Φ) (NullSet : Set Φ)
    (pVal : Φ → Ω → ℝ) (hMeas : ∀ j ∈ J, ∀ φ ∈ branch j, Measurable (pVal φ))
    (hSuper : ∀ φ ∈ NullSet, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | pVal φ ω ≤ u} ≤ u)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | ∃ φ ∈ fixedSequenceSet J branch (fun ψ ↦ pVal ψ ω) δ, φ ∈ NullSet} ≤ min δ 1 ∧
      1 - δ ≤ μ.real {ω | ∀ φ ∈ fixedSequenceSet J branch (fun ψ ↦ pVal ψ ω) δ, φ ∉ NullSet} := by
  classical
  let Bad : Set Ω := {ω | ∃ φ ∈ fixedSequenceSet J branch (fun ψ ↦ pVal ψ ω) δ, φ ∈ NullSet}
  have hBad_meas : MeasurableSet Bad := by
    suffices Bad = ⋃ j ∈ J, ⋃ idx : Fin (branch j).length, ⋃ (_ : (branch j)[idx.1] ∈ NullSet),
        ⋂ m : Fin (branch j).length, ⋂ (_ : m ≤ idx),
          {ω | pVal (branch j)[m.1] ω ≤ δ / (J.card : ℝ)} by
      rw [this]; exact J.measurableSet_biUnion fun j hj ↦ MeasurableSet.iUnion fun idx ↦
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_Iic.preimage (hMeas j hj (branch j)[m.1] (List.getElem_mem m.2))
    ext ω; simp only [Bad, mem_fixedSequenceSet_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_iInter]
    exact ⟨fun ⟨φ, ⟨j, hj, idx, hφ, hall⟩, hnull⟩ ↦ ⟨j, hj, idx, hφ ▸ hnull, hall⟩,
      fun ⟨j, hj, idx, hnull, hall⟩ ↦ ⟨(branch j)[idx.1], ⟨j, hj, idx, rfl, hall⟩, hnull⟩⟩
  have hBad_le : μ.real Bad ≤ δ := by
    rcases lt_or_ge 1 δ with hδ1 | hδ1
    · exact measureReal_le_one.trans hδ1.le
    · rcases J.eq_empty_or_nonempty with rfl | hJ
      · rw [show Bad = ∅ by ext; simp [Bad], measureReal_empty]; exact hδ
      · set u : ℝ := δ / (J.card : ℝ)
        have hJ_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
        have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hδ hJ_pos.le,
          (div_le_self hδ (by exact_mod_cast hJ.card_pos)).trans hδ1⟩
        let BadBranch : ι → Set Ω := fun j ↦ {ω | ∃ idx : Fin (branch j).length,
          (branch j)[idx.1] ∈ NullSet ∧
            ∀ m : Fin (branch j).length, m ≤ idx → pVal (branch j)[m.1] ω ≤ u}
        have hUnion : Bad ⊆ ⋃ j ∈ J, BadBranch j := by
          rintro _ ⟨_, ⟨j, hj, idx, rfl, hall⟩, hn⟩; exact Set.mem_biUnion hj ⟨idx, hn, hall⟩
        have hBranch_le : ∀ j ∈ J, μ.real (BadBranch j) ≤ u := fun j _ ↦ by
          let Nj : Finset (Fin (branch j).length) :=
            Finset.univ.filter fun idx ↦ (branch j)[idx.1] ∈ NullSet
          rcases Nj.eq_empty_or_nonempty with hNj_emp | hNj_ne
          · rw [show BadBranch j = ∅ by
              ext; simp only [BadBranch, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                not_exists, not_and]; intro idx hn _
              exact Finset.notMem_empty idx
                (hNj_emp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩), measureReal_empty]
            exact hu_mem.1
          · let idxMin := Nj.min' hNj_ne
            have hsub : BadBranch j ⊆ {ω | pVal (branch j)[idxMin.1] ω ≤ u} :=
              fun _ ⟨idx, hn, h⟩ ↦
                h idxMin (Nj.min'_le idx (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hn⟩))
            exact (measureReal_mono hsub (measure_ne_top μ _)).trans
              (hSuper _ (Finset.mem_filter.mp (Nj.min'_mem hNj_ne)).2 u hu_mem)
        exact (measureReal_mono hUnion (measure_ne_top μ _)).trans
          ((measureReal_biUnion_finset_le J BadBranch).trans
            ((Finset.sum_le_sum hBranch_le).trans_eq (by simp [u, mul_div_cancel₀ _ hJ_pos.ne'])))
  exact ⟨le_min hBad_le measureReal_le_one, by
    rw [show {ω | ∀ φ ∈ fixedSequenceSet J branch (fun ψ ↦ pVal ψ ω) δ, φ ∉ NullSet} = Badᶜ by
      ext; simp only [Bad, Set.mem_ofPred_eq, Set.mem_compl_iff, not_exists, not_and],
      probReal_compl_eq_one_sub hBad_meas]; linarith⟩
/-- Learn-then-Test single-risk FWER bound in pointwise and `EReal`-supremum forms. -/
theorem ltt_singleRisk_fwer [MeasurableSpace Sample] (D : Measure Sample)
    [IsProbabilityMeasure D] {M : ℕ} (hM : 0 < M) {Φ ι : Type*} (J : Finset ι)
    (branch : ι → List Φ) {loss : Φ → Sample → ℝ}
    (hMeas : ∀ j ∈ J, ∀ φ ∈ branch j, Measurable (loss φ))
    (hBdd : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ s, loss φ s ∈ Set.Icc (0 : ℝ) 1)
    (α : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real
        {cal | ∀ φ ∈ fixedSequenceSet J branch (fun ψ ↦ rcipHBPValue (loss ψ) α cal) δ,
          populationRisk D (loss φ) ≤ (α : ℝ)} ∧
      1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real
        {cal | (⨆ φ ∈ fixedSequenceSet J branch (fun ψ ↦ rcipHBPValue (loss ψ) α cal) δ,
          (populationRisk D (loss φ) : EReal)) ≤ ((α : ℝ) : EReal)} := by
  have h1 : 1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real
      {cal | ∀ φ ∈ fixedSequenceSet J branch (fun ψ ↦ rcipHBPValue (loss ψ) α cal) δ,
        populationRisk D (loss φ) ≤ (α : ℝ)} :=
    (fwer_fixedSequenceSet (Measure.pi fun _ : Fin M ↦ D) J branch
      {φ | (∃ j ∈ J, φ ∈ branch j) ∧ (α : ℝ) < populationRisk D (loss φ)}
      (fun φ cal ↦ rcipHBPValue (loss φ) α cal)
      (fun j hj φ hφ ↦ measurable_rcipHBPValue (hMeas j hj φ hφ) α)
      (fun φ ⟨⟨j, hj, hφ⟩, hlt⟩ u hu ↦
        measureReal_rcipHBPValue_le D hM (hMeas j hj φ hφ) (hBdd j hj φ hφ) hlt.le hu.1 hu.2)
      hδ).2.trans (measureReal_mono fun cal hcal φ hφ ↦ by
        obtain ⟨j, hj, idx, rfl, _⟩ := mem_fixedSequenceSet_iff.mp hφ
        exact le_of_not_gt fun hgt ↦ hcal _ hφ ⟨⟨j, hj, List.getElem_mem idx.2⟩, hgt⟩)
  exact ⟨h1, h1.trans_eq (congrArg _ (by ext cal; simp [iSup_le_iff, EReal.coe_le_coe_iff]))⟩
/-- Learn-then-Test multi-risk FWER bound for `maxRiskPValue` over any nonempty `K`. -/
theorem ltt_multiRisk_fwer [MeasurableSpace Sample] (D : Measure Sample)
    [IsProbabilityMeasure D] {M : ℕ} (hM : 0 < M) {Φ ι κ : Type*} (J : Finset ι)
    (branch : ι → List Φ) (K : Finset κ) (hK : K.Nonempty) {loss : Φ → κ → Sample → ℝ}
    (hMeas : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ k ∈ K, Measurable (loss φ k))
    (hBdd : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ k ∈ K, ∀ s, loss φ k s ∈ Set.Icc (0 : ℝ) 1)
    (α : κ → unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real {cal | ∀ φ ∈ fixedSequenceSet J branch
      (fun ψ ↦ maxRiskPValue K hK (fun k ↦ rcipHBPValue (loss ψ k) (α k) cal)) δ,
      ∀ k ∈ K, populationRisk D (loss φ k) ≤ (α k : ℝ)} := by
  refine (fwer_fixedSequenceSet (Measure.pi fun _ : Fin M ↦ D) J branch
    {φ | (∃ j ∈ J, φ ∈ branch j) ∧ ∃ k ∈ K, (α k : ℝ) < populationRisk D (loss φ k)}
    (fun φ cal ↦ maxRiskPValue K hK (fun k ↦ rcipHBPValue (loss φ k) (α k) cal))
    (fun j hj φ hφ ↦ measurable_maxRiskPValue K hK
      fun k hk ↦ measurable_rcipHBPValue (hMeas j hj φ hφ k hk) (α k))
    (fun φ ⟨⟨j, hj, hφ⟩, k, hk, hlt⟩ u hu ↦ measureReal_maxRiskPValue_le D hM K hK
      (hMeas j hj φ hφ) (hBdd j hj φ hφ) ⟨k, hk, hlt.le⟩ hu.1 hu.2) hδ).2.trans
    (measureReal_mono fun cal hcal φ hφ k hk ↦ ?_)
  obtain ⟨j, hj, idx, rfl, _⟩ := mem_fixedSequenceSet_iff.mp hφ
  exact le_of_not_gt fun hgt ↦ hcal _ hφ ⟨⟨j, hj, List.getElem_mem idx.2⟩, k, hk, hgt⟩
/-- Learn-then-Test two-risk FWER bound for `pairRiskPValue`. -/
theorem ltt_pairRisk_fwer [MeasurableSpace Sample] (D : Measure Sample)
    [IsProbabilityMeasure D] {M : ℕ} (hM : 0 < M) {Φ ι : Type*} (J : Finset ι)
    (branch : ι → List Φ) {loss₁ loss₂ : Φ → Sample → ℝ}
    (hMeas₁ : ∀ j ∈ J, ∀ φ ∈ branch j, Measurable (loss₁ φ))
    (hMeas₂ : ∀ j ∈ J, ∀ φ ∈ branch j, Measurable (loss₂ φ))
    (hBdd₁ : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ s, loss₁ φ s ∈ Set.Icc (0 : ℝ) 1)
    (hBdd₂ : ∀ j ∈ J, ∀ φ ∈ branch j, ∀ s, loss₂ φ s ∈ Set.Icc (0 : ℝ) 1)
    (α₁ α₂ : unitInterval) {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real {cal | ∀ φ ∈ fixedSequenceSet J branch
      (fun ψ ↦ pairRiskPValue (rcipHBPValue (loss₁ ψ) α₁ cal) (rcipHBPValue (loss₂ ψ) α₂ cal)) δ,
      populationRisk D (loss₁ φ) ≤ (α₁ : ℝ) ∧ populationRisk D (loss₂ φ) ≤ (α₂ : ℝ)} := by
  refine (fwer_fixedSequenceSet (Measure.pi fun _ : Fin M ↦ D) J branch
      {φ | (∃ j ∈ J, φ ∈ branch j) ∧
        ((α₁ : ℝ) < populationRisk D (loss₁ φ) ∨ (α₂ : ℝ) < populationRisk D (loss₂ φ))}
    (fun φ cal ↦ pairRiskPValue (rcipHBPValue (loss₁ φ) α₁ cal) (rcipHBPValue (loss₂ φ) α₂ cal))
    (fun j hj φ hφ ↦ measurable_pairRiskPValue (measurable_rcipHBPValue (hMeas₁ j hj φ hφ) α₁)
      (measurable_rcipHBPValue (hMeas₂ j hj φ hφ) α₂))
    (fun φ ⟨⟨j, hj, hφ⟩, hor⟩ u hu ↦ measureReal_pairRiskPValue_le D hM (hMeas₁ j hj φ hφ)
      (hMeas₂ j hj φ hφ) (hBdd₁ j hj φ hφ) (hBdd₂ j hj φ hφ) (hor.imp le_of_lt le_of_lt)
      hu.1 hu.2) hδ).2.trans (measureReal_mono fun cal hcal φ hφ ↦ ?_)
  obtain ⟨j, hj, idx, rfl, _⟩ := mem_fixedSequenceSet_iff.mp hφ
  exact ⟨le_of_not_gt fun h1 ↦ hcal _ hφ ⟨⟨j, hj, List.getElem_mem idx.2⟩, Or.inl h1⟩,
    le_of_not_gt fun h2 ↦ hcal _ hφ ⟨⟨j, hj, List.getElem_mem idx.2⟩, Or.inr h2⟩⟩
end CalibrationEngine

/-! ### Single-Step RCIP Risks, Conformal Reduction, and Risk Control -/
section SingleStepRisks
variable {Θ Ctx Z ActR : Type*}
/-- Optimal-action miscoverage event `{p : Ctx × Z | uStar p.2 ∉ predSet p.1}`. -/
def miscoverageEvent (uStar : Z → ActR) (predSet : Ctx → Set ActR) : Set (Ctx × Z) :=
  {p | uStar p.2 ∉ predSet p.1}
lemma miscoverageEvent_def (uStar : Z → ActR) (predSet : Ctx → Set ActR) :
    miscoverageEvent uStar predSet = {p | uStar p.2 ∉ predSet p.1} := by rfl
@[simp] lemma mem_miscoverageEvent_iff {uStar : Z → ActR} {predSet : Ctx → Set ActR}
    {p : Ctx × Z} : p ∈ miscoverageEvent uStar predSet ↔ uStar p.2 ∉ predSet p.1 := by rfl
/-- `[0, 1]`-valued indicator loss of optimal-action miscoverage. -/
noncomputable def miscoverageLoss (uStar : Z → ActR) (predSet : Ctx → Set ActR) (p : Ctx × Z) :
    ℝ := (miscoverageEvent uStar predSet).indicator (fun _ ↦ 1) p
lemma miscoverageLoss_def (uStar : Z → ActR) (predSet : Ctx → Set ActR) (p : Ctx × Z) :
    miscoverageLoss uStar predSet p =
      (miscoverageEvent uStar predSet).indicator (fun _ ↦ 1) p := by rfl
lemma miscoverageLoss_mem_Icc (uStar : Z → ActR) (predSet : Ctx → Set ActR) (p : Ctx × Z) :
    miscoverageLoss uStar predSet p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : p ∈ miscoverageEvent uStar predSet <;> simp [miscoverageLoss_def, hp]
/-- Single-step optimal-action miscoverage risk `D.real (miscoverageEvent uStar predSet)`. -/
noncomputable def miscoverageRisk [MeasurableSpace Ctx] [MeasurableSpace Z]
    (D : Measure (Ctx × Z)) (uStar : Z → ActR) (predSet : Ctx → Set ActR) : ℝ :=
  D.real (miscoverageEvent uStar predSet)
lemma miscoverageRisk_def [MeasurableSpace Ctx] [MeasurableSpace Z] (D : Measure (Ctx × Z))
    (uStar : Z → ActR) (predSet : Ctx → Set ActR) :
    miscoverageRisk D uStar predSet = D.real (miscoverageEvent uStar predSet) := by rfl
/-- Expected `miscoverageLoss` under `D` equals `miscoverageRisk`. -/
theorem populationRisk_miscoverageLoss_eq_miscoverageRisk [MeasurableSpace Ctx]
    [MeasurableSpace Z] (D : Measure (Ctx × Z)) {uStar : Z → ActR} {predSet : Ctx → Set ActR}
    (hMeas : MeasurableSet (miscoverageEvent uStar predSet)) :
    populationRisk D (miscoverageLoss uStar predSet) = miscoverageRisk D uStar predSet :=
  populationRisk_indicator_eq_measureReal D hMeas
/-- Under `rcipDeploy` on finite sets, suboptimal/failed execution probability is bounded by
`miscoverageRisk`. -/
theorem deploymentFailureProb_le_miscoverageRisk [MeasurableSpace Ctx] [MeasurableSpace Z]
    (D : Measure (Ctx × Z)) [IsFiniteMeasure D] (uStar : Z → ActR) {predSet : Ctx → Set ActR}
    (hFin : ∀ x, (predSet x).Finite) :
    D.real {p | (rcipDeploy uStar (predSet p.1) p.2).executedAction? ≠ some (uStar p.2)} ≤
      miscoverageRisk D uStar predSet :=
  measureReal_mono fun p hp ↦ ((executedAction?_rcipDeploy_ne_some_iff (hFin p.1)).mp hp).1
/-- Conformal nonconformity score `1 - aggregatedActionScore g uStar θ xBar z` for coverage. -/
noncomputable def actionNonconformityScore [Fintype Z] (g : Θ → Ctx → Z → ℝ) (uStar : Z → ActR)
    (θ : Θ) (xBar : Ctx) (z : Z) : ℝ := 1 - aggregatedActionScore g uStar θ xBar z
lemma actionNonconformityScore_def [Fintype Z] (g : Θ → Ctx → Z → ℝ) (uStar : Z → ActR) (θ : Θ)
    (xBar : Ctx) (z : Z) :
    actionNonconformityScore g uStar θ xBar z =
      1 - aggregatedActionScore g uStar θ xBar z := by rfl
/-- Conformal reduction: `uStar z ∈ predictedActionSet` iff nonconformity is `≤ 1 - lam`. -/
theorem mem_predictedActionSet_iff_nonconformityScore_le [Fintype Z] (g : Θ → Ctx → Z → ℝ)
    (uStar : Z → ActR) (lam : ℝ) (θ : Θ) (xBar : Ctx) (z : Z) :
    uStar z ∈ predictedActionSet g uStar lam θ xBar ↔
      actionNonconformityScore g uStar θ xBar z ≤ 1 - lam := by
  rw [uStar_mem_predictedActionSet_iff, actionNonconformityScore_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Human-help trigger event `{p : Ctx × Z | 1 < (predSet p.1).ncard}` of non-singleton sets. -/
def helpEvent (predSet : Ctx → Set ActR) : Set (Ctx × Z) := {p | 1 < (predSet p.1).ncard}
lemma helpEvent_def (predSet : Ctx → Set ActR) :
    helpEvent (Z := Z) predSet = {p | 1 < (predSet p.1).ncard} := by rfl
@[simp] lemma mem_helpEvent_iff {predSet : Ctx → Set ActR} {p : Ctx × Z} :
    p ∈ helpEvent predSet ↔ 1 < (predSet p.1).ncard := by rfl
/-- `[0, 1]`-valued indicator loss of requesting human help. -/
noncomputable def helpLoss (predSet : Ctx → Set ActR) (p : Ctx × Z) : ℝ :=
  (helpEvent predSet).indicator (fun _ ↦ 1) p
lemma helpLoss_def (predSet : Ctx → Set ActR) (p : Ctx × Z) :
    helpLoss predSet p = (helpEvent predSet).indicator (fun _ ↦ 1) p := by rfl
lemma helpLoss_mem_Icc (predSet : Ctx → Set ActR) (p : Ctx × Z) :
    helpLoss predSet p ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hp : p ∈ helpEvent predSet <;> simp [helpLoss_def, hp]
/-- Single-step human-help rate `D.real (helpEvent predSet)`. -/
noncomputable def helpRisk [MeasurableSpace Ctx] [MeasurableSpace Z] (D : Measure (Ctx × Z))
    (predSet : Ctx → Set ActR) : ℝ := D.real (helpEvent predSet)
lemma helpRisk_def [MeasurableSpace Ctx] [MeasurableSpace Z] (D : Measure (Ctx × Z))
    (predSet : Ctx → Set ActR) : helpRisk D predSet = D.real (helpEvent predSet) := by rfl
/-- Expected `helpLoss` under `D` equals `helpRisk`. -/
theorem populationRisk_helpLoss_eq_helpRisk [MeasurableSpace Ctx] [MeasurableSpace Z]
    (D : Measure (Ctx × Z)) {predSet : Ctx → Set ActR}
    (hMeas : MeasurableSet (helpEvent (Z := Z) predSet)) :
    populationRisk D (helpLoss predSet) = helpRisk D predSet :=
  populationRisk_indicator_eq_measureReal D hMeas
/-- Predicate characterizing whether `RCIPDeployment` queries human assistance. -/
def IsHumanHelpTriggered : RCIPDeployment ActR → Prop | .humanHelp _ => True | _ => False
lemma isHumanHelpTriggered_def (d : RCIPDeployment ActR) :
    IsHumanHelpTriggered d = match d with | .humanHelp _ => True | _ => False := by rfl
@[simp] lemma isHumanHelpTriggered_autonomous (u : ActR) :
    IsHumanHelpTriggered (RCIPDeployment.autonomous u) ↔ False := by rfl
@[simp] lemma isHumanHelpTriggered_humanHelp (u : ActR) :
    IsHumanHelpTriggered (RCIPDeployment.humanHelp u) ↔ True := by rfl
@[simp] lemma isHumanHelpTriggered_failed :
    IsHumanHelpTriggered (RCIPDeployment.failed : RCIPDeployment ActR) ↔ False := by rfl
/-- For finite `predSet`, `rcipDeploy` requests human assistance iff `1 < predSet.ncard`. -/
theorem isHumanHelpTriggered_rcipDeploy_iff (uStar : Z → ActR) {predSet : Set ActR}
    (hFin : predSet.Finite) (zTrue : Z) :
    IsHumanHelpTriggered (rcipDeploy uStar predSet zTrue) ↔ 1 < predSet.ncard := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [rcipDeploy_of_one_lt_ncard uStar hFin h zTrue]⟩
  by_contra hle; rcases (Set.ncard_le_one_iff_eq hFin).mp (not_lt.mp hle) with rfl | ⟨u, rfl⟩ <;>
    simp at h
section PredictedSetMeasurability
variable [MeasurableSpace Ctx] [Fintype Z] [MeasurableSpace Z] {g : Θ → Ctx → Z → ℝ}
  (uStar : Z → ActR) (lam : ℝ) {θ : Θ}
lemma measurableSet_miscoverageEvent_predictedActionSet [MeasurableSingletonClass Z]
    (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z)) :
    MeasurableSet (miscoverageEvent uStar (predictedActionSet g uStar lam θ)) :=
  measurableSet_prod_notMem_predictedActionSet uStar lam hg
lemma measurable_miscoverageLoss_predictedActionSet [MeasurableSingletonClass Z]
    (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z)) :
    Measurable (miscoverageLoss uStar (predictedActionSet g uStar lam θ)) :=
  measurable_const.indicator (measurableSet_miscoverageEvent_predictedActionSet uStar lam hg)
lemma measurableSet_helpEvent_predictedActionSet (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z)) :
    MeasurableSet (helpEvent (Z := Z) (predictedActionSet g uStar lam θ)) :=
  (measurableSet_one_lt_ncard_predictedActionSet uStar lam hg).preimage measurable_fst
lemma measurable_helpLoss_predictedActionSet (hg : ∀ z, Measurable (fun xBar ↦ g θ xBar z)) :
    Measurable (helpLoss (Z := Z) (predictedActionSet g uStar lam θ)) :=
  measurable_const.indicator (measurableSet_helpEvent_predictedActionSet uStar lam hg)
end PredictedSetMeasurability
/-! #### Single-Step Single-Risk and Multi-Risk Calibration Propositions -/
section Propositions
variable {ι : Type*} [MeasurableSpace Ctx] [Fintype Z] [MeasurableSpace Z]
  [MeasurableSingletonClass Z] (D : Measure (Ctx × Z)) [IsProbabilityMeasure D]
  {g : Θ → Ctx → Z → ℝ} (uStar : Z → ActR)
/-- Single-step single-risk calibration bounding miscoverage and deployment failure by `α₁`. -/
theorem singleStep_singleRisk_control (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    {M : ℕ} (hM : 0 < M) (J : Finset ι) (branch : ι → List (ℝ × Θ)) (α₁ : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let ΦHat := fun cal : Fin M → Ctx × Z ↦ fixedSequenceSet J branch (fun φ : ℝ × Θ ↦
      rcipHBPValue (miscoverageLoss uStar (predictedActionSet g uStar φ.1 φ.2)) α₁ cal) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real {cal | ∀ φ ∈ ΦHat cal,
      miscoverageRisk D uStar (predictedActionSet g uStar φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        D.real {p | (rcipDeploy uStar (predictedActionSet g uStar φ.1 φ.2 p.1)
          p.2).executedAction? ≠ some (uStar p.2)} ≤ (α₁ : ℝ)} := by
  intro ΦHat; refine (ltt_singleRisk_fwer D hM J branch
    (fun _ _ φ _ ↦ measurable_miscoverageLoss_predictedActionSet uStar φ.1 (hg φ.2))
    (fun _ _ φ _ s ↦ miscoverageLoss_mem_Icc uStar (predictedActionSet g uStar φ.1 φ.2) s)
    α₁ hδ).1.trans (measureReal_mono fun cal hcal φ hφ ↦ ?_)
  have hcov : miscoverageRisk D uStar (predictedActionSet g uStar φ.1 φ.2) ≤ (α₁ : ℝ) :=
    (populationRisk_miscoverageLoss_eq_miscoverageRisk D
      (measurableSet_miscoverageEvent_predictedActionSet uStar φ.1 (hg φ.2))).symm.trans_le
      (hcal φ hφ)
  exact ⟨hcov, (deploymentFailureProb_le_miscoverageRisk D uStar
    (finite_predictedActionSet g uStar φ.1 φ.2)).trans hcov⟩
/-- Selector corollary for single-step single-risk calibration whenever `ΦHat cal` is nonempty. -/
theorem singleStep_singleRisk_selector_control (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    {M : ℕ} (hM : 0 < M) (J : Finset ι) (branch : ι → List (ℝ × Θ)) (α₁ : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) (sel : (Fin M → Ctx × Z) → ℝ × Θ) :
    let ΦHat := fun cal : Fin M → Ctx × Z ↦ fixedSequenceSet J branch (fun φ : ℝ × Θ ↦
      rcipHBPValue (miscoverageLoss uStar (predictedActionSet g uStar φ.1 φ.2)) α₁ cal) δ
    (∀ cal, (ΦHat cal).Nonempty → sel cal ∈ ΦHat cal) →
      1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real {cal | (ΦHat cal).Nonempty →
        miscoverageRisk D uStar (predictedActionSet g uStar (sel cal).1 (sel cal).2) ≤ (α₁ : ℝ) ∧
          D.real {p | (rcipDeploy uStar (predictedActionSet g uStar (sel cal).1 (sel cal).2 p.1)
            p.2).executedAction? ≠ some (uStar p.2)} ≤ (α₁ : ℝ)} := by
  intro ΦHat hSel; exact (singleStep_singleRisk_control D uStar hg hM J branch α₁ hδ).trans
    (measureReal_mono fun cal hcal hne ↦ hcal (sel cal) (hSel cal hne))
/-- Coarse-grid single-step single-risk calibration on `gridFixedSequenceSet`. -/
theorem singleStep_singleRisk_grid_control (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    {M N : ℕ} (hM : 0 < M) (φGrid : Fin N → ℝ × Θ) (J : Finset (Fin N)) (α₁ : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let ΦHat := fun cal : Fin M → Ctx × Z ↦ gridFixedSequenceSet φGrid J (fun φ : ℝ × Θ ↦
      rcipHBPValue (miscoverageLoss uStar (predictedActionSet g uStar φ.1 φ.2)) α₁ cal) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real {cal | ∀ φ ∈ ΦHat cal,
      miscoverageRisk D uStar (predictedActionSet g uStar φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        D.real {p | (rcipDeploy uStar (predictedActionSet g uStar φ.1 φ.2 p.1)
          p.2).executedAction? ≠ some (uStar p.2)} ≤ (α₁ : ℝ)} := by
  intro ΦHat; simp_rw [ΦHat, gridFixedSequenceSet_eq_fixedSequenceSet]
  exact singleStep_singleRisk_control D uStar hg hM J _ α₁ hδ
/-- Single-step multi-risk calibration bounding miscoverage (`α₁`), help (`α₂`), and failure. -/
theorem singleStep_multiRisk_control (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    {M : ℕ} (hM : 0 < M) (J : Finset ι) (branch : ι → List (ℝ × Θ)) (α₁ α₂ : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let ΦHat := fun cal : Fin M → Ctx × Z ↦ fixedSequenceSet J branch (fun φ : ℝ × Θ ↦
      pairRiskPValue
        (rcipHBPValue (miscoverageLoss uStar (predictedActionSet g uStar φ.1 φ.2)) α₁ cal)
        (rcipHBPValue (helpLoss (predictedActionSet g uStar φ.1 φ.2)) α₂ cal)) δ
    1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real {cal | ∀ φ ∈ ΦHat cal,
      miscoverageRisk D uStar (predictedActionSet g uStar φ.1 φ.2) ≤ (α₁ : ℝ) ∧
        helpRisk D (predictedActionSet g uStar φ.1 φ.2) ≤ (α₂ : ℝ) ∧
        D.real {p | (rcipDeploy uStar (predictedActionSet g uStar φ.1 φ.2 p.1)
          p.2).executedAction? ≠ some (uStar p.2)} ≤ (α₁ : ℝ)} := by
  intro ΦHat; refine (ltt_pairRisk_fwer D hM J branch
    (fun _ _ φ _ ↦ measurable_miscoverageLoss_predictedActionSet uStar φ.1 (hg φ.2))
    (fun _ _ φ _ ↦ measurable_helpLoss_predictedActionSet uStar φ.1 (hg φ.2))
    (fun _ _ φ _ s ↦ miscoverageLoss_mem_Icc uStar (predictedActionSet g uStar φ.1 φ.2) s)
    (fun _ _ φ _ s ↦ helpLoss_mem_Icc (predictedActionSet g uStar φ.1 φ.2) s)
    α₁ α₂ hδ).trans (measureReal_mono fun cal hcal φ hφ ↦ ?_)
  obtain ⟨h1, h2⟩ := hcal φ hφ
  have hcov : miscoverageRisk D uStar (predictedActionSet g uStar φ.1 φ.2) ≤ (α₁ : ℝ) :=
    (populationRisk_miscoverageLoss_eq_miscoverageRisk D
      (measurableSet_miscoverageEvent_predictedActionSet uStar φ.1 (hg φ.2))).symm.trans_le h1
  exact ⟨hcov, (populationRisk_helpLoss_eq_helpRisk D
      (measurableSet_helpEvent_predictedActionSet uStar φ.1 (hg φ.2))).symm.trans_le h2,
    (deploymentFailureProb_le_miscoverageRisk D uStar
      (finite_predictedActionSet g uStar φ.1 φ.2)).trans hcov⟩
/-- Selector corollary for single-step multi-risk calibration whenever `ΦHat cal` is nonempty. -/
theorem singleStep_multiRisk_selector_control (hg : ∀ θ z, Measurable (fun xBar ↦ g θ xBar z))
    {M : ℕ} (hM : 0 < M) (J : Finset ι) (branch : ι → List (ℝ × Θ)) (α₁ α₂ : unitInterval)
    {δ : ℝ} (hδ : 0 ≤ δ) (sel : (Fin M → Ctx × Z) → ℝ × Θ) :
    let ΦHat := fun cal : Fin M → Ctx × Z ↦ fixedSequenceSet J branch (fun φ : ℝ × Θ ↦
      pairRiskPValue
        (rcipHBPValue (miscoverageLoss uStar (predictedActionSet g uStar φ.1 φ.2)) α₁ cal)
        (rcipHBPValue (helpLoss (predictedActionSet g uStar φ.1 φ.2)) α₂ cal)) δ
    (∀ cal, (ΦHat cal).Nonempty → sel cal ∈ ΦHat cal) →
      1 - δ ≤ (Measure.pi fun _ : Fin M ↦ D).real {cal | (ΦHat cal).Nonempty →
        miscoverageRisk D uStar (predictedActionSet g uStar (sel cal).1 (sel cal).2) ≤ (α₁ : ℝ) ∧
          helpRisk D (predictedActionSet g uStar (sel cal).1 (sel cal).2) ≤ (α₂ : ℝ) ∧
          D.real {p | (rcipDeploy uStar (predictedActionSet g uStar (sel cal).1 (sel cal).2 p.1)
            p.2).executedAction? ≠ some (uStar p.2)} ≤ (α₁ : ℝ)} := by
  intro ΦHat hSel; exact (singleStep_multiRisk_control D uStar hg hM J branch α₁ α₂ hδ).trans
    (measureReal_mono fun cal hcal hne ↦ hcal (sel cal) (hSel cal hne))
end Propositions
end SingleStepRisks

/-! ### Intended-Domain Single-Step Multi-Risk Non-Vacuity Witness -/
/-- Discrete measurable space on the four-category tabletop intent type `SortingIntent`. -/
instance instMeasurableSpaceSortingIntent : MeasurableSpace SortingIntent := ⊤
/-- Singleton measurability for discrete `SortingIntent`. -/
instance instMeasurableSingletonClassSortingIntent : MeasurableSingletonClass SortingIntent :=
  ⟨fun _ ↦ trivial⟩
private noncomputable def sortingWitnessLogits (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    SortingIntent → ℝ | .vegetables | .produce => θ * x 0 | .toys => θ * x 1 | .orange => 0
private lemma measurable_sortingWitnessLogits (θ : ℝ) (z : SortingIntent) :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ sortingWitnessLogits θ x z) := by
  cases z with
  | vegetables | produce =>
    exact measurable_const.mul (EuclideanSpace.proj 0).continuous.measurable
  | toys => exact measurable_const.mul (EuclideanSpace.proj 1).continuous.measurable
  | orange => exact measurable_const
private lemma sum_sortingIntent {f : SortingIntent → ℝ} :
    (∑ z : SortingIntent, f z) = f .vegetables + f .produce + f .toys + f .orange := by
  rw [show (Finset.univ : Finset SortingIntent) = {.vegetables, .produce, .toys, .orange} by
    ext z; cases z <;> simp]; simp [add_assoc]
private lemma ne_vec_00_10 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[1, 0] :=
  fun h ↦ by have h0 := congrArg (· 0) h; norm_num at h0
private lemma ne_vec_00_01 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 1] :=
  fun h ↦ by have h1 := congrArg (· 1) h; norm_num at h1
private lemma ne_vec_10_01 : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 1] :=
  fun h ↦ by have h0 := congrArg (· 0) h; norm_num at h0
private lemma sortingWitness_agg (x : EuclideanSpace ℝ (Fin 2)) (z : SortingIntent) :
    let wV := Real.exp (Real.log 4 * x 0); let wT := Real.exp (Real.log 4 * x 1)
    aggregatedActionScore (intentConfidence sortingWitnessLogits) sortingIntentBin (Real.log 4)
      x z = match z with
      | .vegetables | .produce => (wV + wV) / (wV + wV + wT + 1)
      | .toys => wT / (wV + wV + wT + 1) | .orange => 1 / (wV + wV + wT + 1) := by
  dsimp only; rw [aggregatedActionScore_eq_sum_ite]
  simp only [intentConfidence_eq_div, sum_sortingIntent, sortingWitnessLogits, Real.exp_zero,
    sortingIntentBin_vegetables, sortingIntentBin_produce, sortingIntentBin_toys,
    sortingIntentBin_orange]
  cases z <;> simp only [sortingIntentBin_vegetables, sortingIntentBin_produce,
    sortingIntentBin_toys, sortingIntentBin_orange, ne_vec_00_10, ne_vec_00_10.symm,
    ne_vec_00_01, ne_vec_00_01.symm, ne_vec_10_01, ne_vec_10_01.symm, ↓reduceIte] <;> ring
/-- Single-step multi-risk witness on `EuclideanSpace ℝ (Fin 2) × SortingIntent` with positive
miscoverage and help risks in `(0, 1 / 2)` and positive probability of nonempty `ΦHat`. -/
theorem singleStep_multiRisk_witness :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 2) × SortingIntent))
      (G : ℝ → EuclideanSpace ℝ (Fin 2) → SortingIntent → ℝ)
      (branch : Unit → List (ℝ × ℝ)) (α₁ α₂ : unitInterval),
      IsProbabilityMeasure D ∧ (α₁ : ℝ) = 1 / 2 ∧ (α₂ : ℝ) = 1 / 2 ∧
      (∀ θ z, Measurable (fun xBar ↦ intentConfidence G θ xBar z)) ∧
      let g := intentConfidence G
      let ΦHat := fun cal : Fin 2 → EuclideanSpace ℝ (Fin 2) × SortingIntent ↦
        fixedSequenceSet ({()} : Finset Unit) branch (fun φ : ℝ × ℝ ↦ pairRiskPValue
          (rcipHBPValue (miscoverageLoss sortingIntentBin
            (predictedActionSet g sortingIntentBin φ.1 φ.2)) α₁ cal)
          (rcipHBPValue (helpLoss (predictedActionSet g sortingIntentBin φ.1 φ.2)) α₂ cal))
          (1 / 2)
      0 < miscoverageRisk D sortingIntentBin
        (predictedActionSet g sortingIntentBin (3 / 10) (Real.log 4)) ∧
      0 < helpRisk D (predictedActionSet g sortingIntentBin (3 / 10) (Real.log 4)) ∧
      0 < (Measure.pi fun _ : Fin 2 ↦ D).real {cal | (ΦHat cal).Nonempty} ∧
      1 / 2 ≤ (Measure.pi fun _ : Fin 2 ↦ D).real {cal | ∀ φ ∈ ΦHat cal,
        miscoverageRisk D sortingIntentBin (predictedActionSet g sortingIntentBin φ.1 φ.2) ≤
          (α₁ : ℝ) ∧ helpRisk D (predictedActionSet g sortingIntentBin φ.1 φ.2) ≤ (α₂ : ℝ) ∧
        D.real {p | (rcipDeploy sortingIntentBin
          (predictedActionSet g sortingIntentBin φ.1 φ.2 p.1) p.2).executedAction? ≠
            some (sortingIntentBin p.2)} ≤ (α₁ : ℝ)} := by
  have h4 : Real.exp (Real.log 4) = 4 := Real.exp_log (by norm_num)
  let s₁ : EuclideanSpace ℝ (Fin 2) × SortingIntent := (!₂[1, 0], .vegetables)
  let s₃ : EuclideanSpace ℝ (Fin 2) × SortingIntent := (!₂[1, 1], .toys)
  let s₄ : EuclideanSpace ℝ (Fin 2) × SortingIntent := (!₂[0, 0], .orange)
  let D : Measure (EuclideanSpace ℝ (Fin 2) × SortingIntent) :=
    (4 : ℝ≥0∞)⁻¹ • (Measure.dirac s₁ + Measure.dirac s₁ + Measure.dirac s₃ + Measure.dirac s₄)
  have hq_pos : (0 : ℝ≥0∞) < (4 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  have hProb : IsProbabilityMeasure D := ⟨by
    simp only [D, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let α : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let branch : Unit → List (ℝ × ℝ) := fun _ ↦ [(3 / 10, Real.log 4)]
  have hg : ∀ θ z, Measurable (fun xBar ↦ intentConfidence sortingWitnessLogits θ xBar z) :=
    fun θ z ↦ measurable_intentConfidence (measurable_sortingWitnessLogits θ) z
  let g := intentConfidence sortingWitnessLogits
  let P := predictedActionSet g sortingIntentBin (3 / 10) (Real.log 4)
  let ΦHat := fun cal : Fin 2 → EuclideanSpace ℝ (Fin 2) × SortingIntent ↦
    fixedSequenceSet ({()} : Finset Unit) branch (fun φ : ℝ × ℝ ↦ pairRiskPValue
      (rcipHBPValue (miscoverageLoss sortingIntentBin
        (predictedActionSet g sortingIntentBin φ.1 φ.2)) α cal)
      (rcipHBPValue (helpLoss (predictedActionSet g sortingIntentBin φ.1 φ.2)) α cal)) (1 / 2)
  have hs₄_miscov : s₄ ∈ miscoverageEvent sortingIntentBin P := by
    rw [mem_miscoverageEvent_iff, uStar_mem_predictedActionSet_iff, sortingWitness_agg]
    simp [s₄]; norm_num
  have hs₃_help : s₃ ∈ helpEvent (Z := SortingIntent) P := by
    rw [mem_helpEvent_iff, one_lt_ncard_predictedActionSet_iff]
    exact ⟨.vegetables, .toys,
      by rw [sortingIntentBin_vegetables, sortingIntentBin_toys]; exact ne_vec_00_10,
      by rw [sortingWitness_agg]; simp [s₃, h4]; norm_num,
      by rw [sortingWitness_agg]; simp [s₃, h4]; norm_num⟩
  have hs₁_not_miscov : s₁ ∉ miscoverageEvent sortingIntentBin P := by
    rw [mem_miscoverageEvent_iff, not_not, uStar_mem_predictedActionSet_iff, sortingWitness_agg]
    simp [s₁, h4]; norm_num
  have hs₁_not_help : s₁ ∉ helpEvent (Z := SortingIntent) P := by
    rw [mem_helpEvent_iff, one_lt_ncard_predictedActionSet_iff]; rintro ⟨z₁, z₂, hne, h1, h2⟩
    have hz : ∀ z, 3 / 10 ≤ aggregatedActionScore g sortingIntentBin (Real.log 4) !₂[1, 0] z →
        sortingIntentBin z = !₂[0, 0] := fun z hz ↦ by
      rw [sortingWitness_agg] at hz
      cases z <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
        Real.exp_zero, h4] at hz <;> [exact sortingIntentBin_vegetables;
          exact sortingIntentBin_produce; norm_num at hz; norm_num at hz]
    exact hne ((hz z₁ h1).trans (hz z₂ h2).symm)
  have hcov_ge : (4 : ℝ≥0∞)⁻¹ ≤ D (miscoverageEvent sortingIntentBin P) := by
    simp only [D, smul_apply, add_apply, Measure.dirac_apply_of_mem hs₄_miscov, smul_eq_mul]
    exact le_mul_of_one_le_right hq_pos.le le_add_self
  have hhelp_ge : (4 : ℝ≥0∞)⁻¹ ≤ D (helpEvent (Z := SortingIntent) P) := by
    simp only [D, smul_apply, add_apply, Measure.dirac_apply_of_mem hs₃_help, smul_eq_mul]
    exact le_mul_of_one_le_right hq_pos.le (le_add_self.trans le_self_add)
  let cal₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) × SortingIntent := fun _ ↦ s₁
  have hcal₀_ne : (ΦHat cal₀).Nonempty := by
    refine ⟨(3 / 10, Real.log 4), mem_fixedSequenceSet_iff.mpr ⟨(), Finset.mem_singleton_self (),
      ⟨0, Nat.zero_lt_one⟩, rfl, fun m _ ↦ ?_⟩⟩; rw [Fin.eq_zero m]
    change pairRiskPValue (rcipHBPValue (miscoverageLoss sortingIntentBin P) α cal₀)
      (rcipHBPValue (helpLoss P) α cal₀) ≤ (1 / 2) / (({()} : Finset Unit).card : ℝ)
    rw [Finset.card_singleton, Nat.cast_one, div_one, pairRiskPValue_le_iff,
      rcipHBPValue_eq_zero_eval α
        (by simp [empiricalRisk_def, miscoverageLoss_def, cal₀, hs₁_not_miscov]),
      rcipHBPValue_eq_zero_eval α (by simp [empiricalRisk_def, helpLoss_def, cal₀, hs₁_not_help])]
    norm_num [α]
  have hPi_pos : 0 < (Measure.pi fun _ : Fin 2 ↦ D).real {cal | (ΦHat cal).Nonempty} := by
    have hDs₁ : (4 : ℝ≥0∞)⁻¹ ≤ D {s₁} := by
      simp only [D, smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton s₁),
        smul_eq_mul]
      exact le_mul_of_one_le_right hq_pos.le ((le_self_add.trans le_self_add).trans le_self_add)
    have hpi_pos : 0 < (Measure.pi fun _ : Fin 2 ↦ D)
        (Set.univ.pi fun _ : Fin 2 ↦ ({s₁} : Set _)) := by
      rw [Measure.pi_pi, Fin.prod_univ_two]
      exact (ENNReal.mul_pos hq_pos.ne' hq_pos.ne').trans_le (mul_le_mul' hDs₁ hDs₁)
    refine lt_of_lt_of_le (ENNReal.toReal_pos hpi_pos.ne' (measure_ne_top _ _))
      (measureReal_mono fun cal hcal ↦ ?_)
    exact (funext fun i ↦ Set.mem_singleton_iff.mp (hcal i trivial) : cal = cal₀) ▸ hcal₀_ne
  exact ⟨D, sortingWitnessLogits, branch, α, α, hProb, rfl, rfl, hg,
    ENNReal.toReal_pos (hq_pos.trans_le hcov_ge).ne' (measure_ne_top D _),
    ENNReal.toReal_pos (hq_pos.trans_le hhelp_ge).ne' (measure_ne_top D _), hPi_pos,
    (by norm_num : (1 : ℝ) / 2 = 1 - 1 / 2).trans_le (singleStep_multiRisk_control D
      sortingIntentBin hg (by decide : 0 < 2) ({()} : Finset Unit) branch α α
      (by norm_num : (0 : ℝ) ≤ 1 / 2))⟩
end Papers.arxiv_2403_15959
