module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Obermüller, Jannis Clausius, Marvin
   Geiselhart, Stephan ten Brink, "Bounds for Joint Detection and Decoding on the Binary-Input
   AWGN Channel", arXiv:2409.01119 (v1), https://arxiv.org/abs/2409.01119v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01119.Converse

/-!
# Achievability Bound for Decoder-Aided Detection (DAD) on the BI-AWGN Channel

This module formalizes Section III.B (Theorem 2 and the calibrated-threshold iterative code-size
achievability bound) of Simon Obermüller, Jannis Clausius, Marvin Geiselhart (Rübenacke), and
Stephan ten Brink, *Bounds for Joint Detection and Decoding on the Binary-Input AWGN Channel*
(`arXiv:2409.01119v1`):

1. **Canonical measurable maximum-correlation (ML) decoder**:
   construction of `maxCorrDecoder` selecting the least index achieving `dadCorrStat`, proof of
   ML optimality `isMaxCorrDecoder_maxCorrDecoder`, fiber measurability
   `measurableSet_maxCorrDecoder_eq`, and specialization of the Weinberger–Merhav optimal JDD
   rule to `maxCorrDecoder`.
2. **Theorem 2 (`\label{thm:dad_ach_bound}`, Equations (10)–(11))**:
   union bound on false alarm rate $P_{\mathrm{FA}} \le M \cdot Q(\gamma / \sqrt{n\sigma^2})$
   (`dad_falseAlarmRate_le`), missed detection upper bound
   $P_{\mathrm{MD}} \le 1 - Q((\gamma - n) / \sqrt{n\sigma^2})$ (`dad_missedDetectionRate_le`),
   inclusive error rate upper bound $P_{\mathrm{IE}} \le
   P_{\mathrm{MD}} + P_{\mathrm{CW}}$ (`dad_inclusiveErrorRate_le`), and the combined achievability
   theorems `thm_dad_ach_bound` and `thm_dad_ach_bound_maxCorrDecoder`.
3. **Threshold calibration and iterative code-size achievability bound** (`main.tex`, lines
   416–433):
   calibrated threshold $\gamma = \sqrt{n\sigma^2}\,Q^{-1}(\epsilon_{\mathrm{FA}} / M)$
   (`dadCalibratedThreshold`), residual synchronous decoding error budget
   $\tilde{p}_e = \epsilon_{\mathrm{IE}} - 1 + Q(Q^{-1}(\epsilon_{\mathrm{FA}} / M) -
   \sqrt{n / \sigma^2})$ (`dadResidualErrorBudget`), maximum detectable code size
   $\lfloor \epsilon_{\mathrm{FA}} / Q(Q^{-1}(1 - \epsilon_{\mathrm{MD}}) + \sqrt{n / \sigma^2})
   \rfloor$ (`dadMaxDetectableCodeSize`), exact equivalence
   `dad_codeSize_le_iff_calibrated_missedDetection`, subcodebook expurgation
   `exists_subcodebook_syncCodewordErrorRate_le`, and the full achievability theorem
   `exists_dad_achievable_of_codeSize_le_min`.

## Main declarations

- `Papers.arxiv_2409_01119.maxCorrDecoder`,
  `Papers.arxiv_2409_01119.isMaxCorrDecoder_maxCorrDecoder`,
  `Papers.arxiv_2409_01119.measurableSet_maxCorrDecoder_eq`
- `Papers.arxiv_2409_01119.dad_falseAlarmRate_le`,
  `Papers.arxiv_2409_01119.dad_missedDetectionRate_le`,
  `Papers.arxiv_2409_01119.dad_inclusiveErrorRate_le`,
  `Papers.arxiv_2409_01119.thm_dad_ach_bound`,
  `Papers.arxiv_2409_01119.thm_dad_ach_bound_maxCorrDecoder`
- `Papers.arxiv_2409_01119.dadCalibratedThreshold`,
  `Papers.arxiv_2409_01119.dadResidualErrorBudget`,
  `Papers.arxiv_2409_01119.dadMaxDetectableCodeSize`,
  `Papers.arxiv_2409_01119.dad_codeSize_le_iff_calibrated_missedDetection`,
  `Papers.arxiv_2409_01119.dad_achievable_of_calibrated_syncError`,
  `Papers.arxiv_2409_01119.exists_dad_achievable_of_codeSize_le_min`

## Source correspondence

- Section III.B, Theorem 2 (`main.tex`, lines 344–412, Equation (10) `\label{eq:pfa_dad_proof}`,
  Equation (11)
  `\label{eq:pmd_dad_proof}`):
  `maxCorrDecoder`, `dad_falseAlarmRate_le`, `dad_missedDetectionRate_le`,
  `dad_inclusiveErrorRate_le`, `thm_dad_ach_bound`, `thm_dad_ach_bound_maxCorrDecoder`.
- Section III.B, Calibrated Threshold and Iterative Code-Size Bound (`main.tex`, lines 416–433):
  `dadCalibratedThreshold`, `dadResidualErrorBudget`, `dadMaxDetectableCodeSize`,
  `dad_falseAlarmRate_calibrated_le`, `dad_missedDetectionRate_calibrated_le`,
  `dad_codeSize_le_iff_calibrated_missedDetection`, `dad_codeSize_le_of_calibrated_missedDetection`,
  `dad_codeSize_le_floor_of_calibrated_missedDetection`, `dad_achievable_of_calibrated_syncError`,
  `exists_subcodebook_syncCodewordErrorRate_le`, `exists_dad_achievable_of_codeSize_le_min`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2409_01119

/-! ### 1. Canonical measurable maximum-correlation (ML) decoder -/

/-- The nonempty set of message indices $m \in \mathcal{M}$ achieving the maximum correlation
$\mathrm{dadCorrStat}(C, h_M, \mathbf{y}) = \max_{m'} \mathbf{x}_{m'}^\mathrm{T}\mathbf{y}$. -/
def maxCorrFinset {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (y : Fin n → ℝ) : Finset (Fin M) :=
  have : DecidablePred (fun m : Fin M ↦ dadCorrStat C hM y ≤ C.codewords m ⬝ᵥ y) :=
    fun _ ↦ Classical.propDecidable _
  Finset.univ.filter (fun m : Fin M ↦ dadCorrStat C hM y ≤ C.codewords m ⬝ᵥ y)

/-- Membership in `maxCorrFinset C hM y` holds iff codeword `m` achieves at least
`dadCorrStat C hM y`. -/
@[simp, grind =]
theorem mem_maxCorrFinset_iff {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (y : Fin n → ℝ) (m : Fin M) :
    m ∈ maxCorrFinset C hM y ↔ dadCorrStat C hM y ≤ C.codewords m ⬝ᵥ y := by
  rw [maxCorrFinset]
  simp

/-- For every $0 < M$ and observation $\mathbf{y} \in \mathbb{R}^n$, `maxCorrFinset C hM y` is
nonempty. -/
theorem maxCorrFinset_nonempty {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (y : Fin n → ℝ) :
    (maxCorrFinset C hM y).Nonempty := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  obtain ⟨m₀, _, hm₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun m' : Fin M ↦ C.codewords m' ⬝ᵥ y)
  refine ⟨m₀, (mem_maxCorrFinset_iff C hM y m₀).mpr ?_⟩
  rw [dadCorrStat_def, hm₀]

/-- **Canonical Maximum-Correlation (ML) Decoder**:
selects the least message index $m \in \mathrm{Fin}\,M$ maximizing the correlation
$\mathbf{x}_m^\mathrm{T}\mathbf{y}$. -/
def maxCorrDecoder {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (y : Fin n → ℝ) : Fin M :=
  (maxCorrFinset C hM y).min' (maxCorrFinset_nonempty C hM y)

/-- Definitional unfolding of `maxCorrDecoder`. -/
lemma maxCorrDecoder_def {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) (y : Fin n → ℝ) :
    maxCorrDecoder C hM y = (maxCorrFinset C hM y).min' (maxCorrFinset_nonempty C hM y) := by
  rw [maxCorrDecoder]

/-- `maxCorrDecoder C hM` is a valid maximum-correlation (ML) decoder for `C`. -/
theorem isMaxCorrDecoder_maxCorrDecoder {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M) :
    IsMaxCorrDecoder C (maxCorrDecoder C hM) := by
  rw [isMaxCorrDecoder_def]
  intro y m
  have hmem : maxCorrDecoder C hM y ∈ maxCorrFinset C hM y := by
    rw [maxCorrDecoder_def]
    exact Finset.min'_mem (maxCorrFinset C hM y) (maxCorrFinset_nonempty C hM y)
  exact (dotProduct_le_dadCorrStat C hM m y).trans
    ((mem_maxCorrFinset_iff C hM y _).mp hmem)

/-- Exact characterization of the decision fibers of `maxCorrDecoder C hM`:
`maxCorrDecoder C hM y = m` iff `m` achieves `dadCorrStat C hM y` and every strictly smaller index
$m' < m$ has strictly smaller correlation. -/
theorem maxCorrDecoder_eq_iff {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (y : Fin n → ℝ) (m : Fin M) :
    maxCorrDecoder C hM y = m ↔
      dadCorrStat C hM y ≤ C.codewords m ⬝ᵥ y ∧
        ∀ m' : Fin M, m' < m → C.codewords m' ⬝ᵥ y < dadCorrStat C hM y := by
  constructor
  · rintro rfl
    refine ⟨(mem_maxCorrFinset_iff C hM y _).mp (by
      rw [maxCorrDecoder_def]
      exact Finset.min'_mem _ (maxCorrFinset_nonempty C hM y)), fun m' hm' ↦ ?_⟩
    by_contra hge
    push Not at hge
    have hle : maxCorrDecoder C hM y ≤ m' := by
      rw [maxCorrDecoder_def]
      exact Finset.min'_le (maxCorrFinset C hM y) m' ((mem_maxCorrFinset_iff C hM y m').mpr hge)
    exact not_le_of_gt hm' hle
  · rintro ⟨hm, hlt⟩
    have hm_mem : m ∈ maxCorrFinset C hM y := (mem_maxCorrFinset_iff C hM y m).mpr hm
    refine le_antisymm (by rw [maxCorrDecoder_def]; exact Finset.min'_le _ m hm_mem) ?_
    by_contra hnot
    push Not at hnot
    have hmin_mem : maxCorrDecoder C hM y ∈ maxCorrFinset C hM y := by
      rw [maxCorrDecoder_def]
      exact Finset.min'_mem _ (maxCorrFinset_nonempty C hM y)
    exact not_lt_of_ge ((mem_maxCorrFinset_iff C hM y _).mp hmin_mem)
      (hlt (maxCorrDecoder C hM y) hnot)

/-- Every decision fiber `{y | maxCorrDecoder C hM y = m}` of `maxCorrDecoder` is measurable. -/
theorem measurableSet_maxCorrDecoder_eq {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (m : Fin M) :
    MeasurableSet {y : Fin n → ℝ | maxCorrDecoder C hM y = m} := by
  have hset : {y : Fin n → ℝ | maxCorrDecoder C hM y = m} =
      {y | dadCorrStat C hM y ≤ C.codewords m ⬝ᵥ y} ∩
        ⋂ m' ∈ (Finset.univ.filter (· < m) : Finset (Fin M)),
          {y | C.codewords m' ⬝ᵥ y < dadCorrStat C hM y} := by
    ext y
    simp [maxCorrDecoder_eq_iff]
  rw [hset]
  refine (measurableSet_le (measurable_dadCorrStat C hM)
    (measurable_dotProduct_left (C.codewords m))).inter ?_
  exact Finset.measurableSet_biInter _ fun m' _ ↦
    measurableSet_lt (measurable_dotProduct_left (C.codewords m')) (measurable_dadCorrStat C hM)

/-- Unconditional specialization of the Weinberger–Merhav optimal JDD Lagrangian theorem
(`optimalJDD_lagrangian_le`) to the canonical measurable ML decoder `maxCorrDecoder C hM`. -/
theorem optimalJDD_lagrangian_le_maxCorrDecoder {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    {v : ℝ≥0} (hv : v ≠ 0) (γa γb : ℝ) (rule : JDDDecisionRule n M)
    (hmeas : ∀ m : Fin M, MeasurableSet {y | rule y = some m}) :
    let rStar := optimalJDDDecisionRule C hM v γa γb (maxCorrDecoder C hM)
    γb * falseAlarmRate v rStar +
        (M : ℝ) * (γa * missedDetectionRate C v rStar + inclusiveErrorRate C v rStar) ≤
      γb * falseAlarmRate v rule +
        (M : ℝ) * (γa * missedDetectionRate C v rule + inclusiveErrorRate C v rule) :=
  optimalJDD_lagrangian_le C hM hv γa γb (maxCorrDecoder C hM)
    (isMaxCorrDecoder_maxCorrDecoder C hM) (measurableSet_maxCorrDecoder_eq C hM) rule hmeas

/-! ### 2. Theorem 2 — Achievability Bound for Decoder-Aided Detection (DAD) -/

/-- The false-alarm rate of `dadDecisionRule C hM dec γ` equals the idle probability of the
maximum-correlation threshold event $\{\mathbf{y} \mid \gamma \le \mathrm{dadCorrStat}(C, h_M,
\mathbf{y})\}$. -/
theorem falseAlarmRate_dadDecisionRule {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (v : ℝ≥0) (dec : (Fin n → ℝ) → Fin M)
    (hmeas_dec : ∀ m : Fin M, MeasurableSet {y | dec y = m}) (γ : ℝ) :
    falseAlarmRate v (dadDecisionRule C hM dec γ) =
      (awgnLaw (idleInput n) v).real {y | γ ≤ dadCorrStat C hM y} := by
  have hmeas : ∀ m : Fin M, MeasurableSet {y | dadDecisionRule C hM dec γ y = some m} :=
    fun m ↦ by
      simp only [dadDecisionRule_eq_some_iff]
      exact (measurableSet_le measurable_const (measurable_dadCorrStat C hM)).inter (hmeas_dec m)
  rw [falseAlarmRate_eq_measureReal_ne_none v _ hmeas]
  congr 1
  ext y
  simp [dadDecisionRule_eq_none_iff]

/-- **DAD False-Alarm Rate Upper Bound** (Equation (10)):
for any BPSK codebook `C : BPSKCodebook n M` ($0 < M$, $n \ne 0$, $v \ne 0$), measurable decoder
`dec : (Fin n → ℝ) → Fin M`, and threshold $\gamma \in \mathbb{R}$,
$P_{\mathrm{FA}} \le M \cdot Q(\gamma / \sqrt{n v})$. -/
theorem dad_falseAlarmRate_le {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (dec : (Fin n → ℝ) → Fin M)
    (hmeas_dec : ∀ m : Fin M, MeasurableSet {y | dec y = m}) (γ : ℝ) :
    falseAlarmRate v (dadDecisionRule C hM dec γ) ≤
      (M : ℝ) * qFunc (γ / √((n : ℝ) * (v : ℝ))) := by
  rw [falseAlarmRate_dadDecisionRule C hM v dec hmeas_dec γ]
  have hunion : {y : Fin n → ℝ | γ ≤ dadCorrStat C hM y} =
      ⋃ m' ∈ (Finset.univ : Finset (Fin M)), {y | γ ≤ C.codewords m' ⬝ᵥ y} := by
    ext y
    simp
  rw [hunion]
  calc (awgnLaw (idleInput n) v).real
        (⋃ m' ∈ (Finset.univ : Finset (Fin M)), {y | γ ≤ C.codewords m' ⬝ᵥ y})
      ≤ ∑ m' : Fin M, (awgnLaw (idleInput n) v).real {y | γ ≤ C.codewords m' ⬝ᵥ y} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _m' : Fin M, qFunc (γ / √((n : ℝ) * (v : ℝ))) :=
        Finset.sum_congr rfl fun m' _ ↦
          measureReal_dotProduct_ge_idleInput (C.isBPSK m') hn hv γ
    _ = (M : ℝ) * qFunc (γ / √((n : ℝ) * (v : ℝ))) := by
        simp

/-- **DAD Missed-Detection Rate Upper Bound** (Equation (11)):
for any BPSK codebook `C : BPSKCodebook n M` ($0 < M$, $n \ne 0$, $v \ne 0$), decoder
`dec : (Fin n → ℝ) → Fin M`, and threshold $\gamma \in \mathbb{R}$,
$P_{\mathrm{MD}} \le 1 - Q((\gamma - n) / \sqrt{n v})$. -/
theorem dad_missedDetectionRate_le {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (dec : (Fin n → ℝ) → Fin M) (γ : ℝ) :
    missedDetectionRate C v (dadDecisionRule C hM dec γ) ≤
      1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [missedDetectionRate_def, div_le_iff₀ hM_pos]
  calc ∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | dadDecisionRule C hM dec γ y = none}
      = ∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | dadCorrStat C hM y < γ} := by
        simp only [dadDecisionRule_eq_none_iff]
    _ ≤ ∑ m : Fin M, (awgnLaw (C.codewords m) v).real {y | C.codewords m ⬝ᵥ y < γ} := by
        refine Finset.sum_le_sum fun m _ ↦ measureReal_mono ?_
        intro y hy
        exact (dotProduct_le_dadCorrStat C hM m y).trans_lt hy
    _ = ∑ _m : Fin M, (1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ)))) :=
        Finset.sum_congr rfl fun m _ ↦
          measureReal_dotProduct_lt_self (C.isBPSK m) hn hv γ
    _ = (1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ)))) * (M : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **DAD Inclusive Error Rate Upper Bound**:
for any BPSK codebook `C : BPSKCodebook n M` ($0 < M$), variance $v$, decoder `dec`, and threshold
$\gamma \in \mathbb{R}$,
$P_{\mathrm{IE}} \le P_{\mathrm{MD}} + P_{\mathrm{CW}}$. -/
theorem dad_inclusiveErrorRate_le {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (v : ℝ≥0) (dec : (Fin n → ℝ) → Fin M) (γ : ℝ) :
    inclusiveErrorRate C v (dadDecisionRule C hM dec γ) ≤
      missedDetectionRate C v (dadDecisionRule C hM dec γ) + syncCodewordErrorRate C v dec := by
  rw [dadDecisionRule_def]
  exact inclusiveErrorRate_jddRuleOfPair_le C v {y | γ ≤ dadCorrStat C hM y} dec

/-- **Achievability Bound for Decoder-Aided Detection (DAD)** (Theorem 2):
for any BPSK codebook `C : BPSKCodebook n M` ($0 < M$) of blocklength $n \ne 0$ over the BI-AWGN
channel with noise variance $v \ne 0$, measurable decoder `dec : (Fin n → ℝ) → Fin M`, and fixed
decision threshold $\gamma \in \mathbb{R}$, the DAD decision rule `dadDecisionRule C hM dec γ`
simultaneously satisfies:
1. $P_{\mathrm{FA}} \le M \cdot Q(\gamma / \sqrt{n v})$,
2. $P_{\mathrm{MD}} \le 1 - Q((\gamma - n) / \sqrt{n v})$,
3. $P_{\mathrm{IE}} \le P_{\mathrm{MD}} + P_{\mathrm{CW}}$. -/
theorem thm_dad_ach_bound {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (dec : (Fin n → ℝ) → Fin M)
    (hmeas_dec : ∀ m : Fin M, MeasurableSet {y | dec y = m}) (γ : ℝ) :
    falseAlarmRate v (dadDecisionRule C hM dec γ) ≤
        (M : ℝ) * qFunc (γ / √((n : ℝ) * (v : ℝ))) ∧
      missedDetectionRate C v (dadDecisionRule C hM dec γ) ≤
        1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) ∧
      inclusiveErrorRate C v (dadDecisionRule C hM dec γ) ≤
        missedDetectionRate C v (dadDecisionRule C hM dec γ) +
          syncCodewordErrorRate C v dec :=
  ⟨dad_falseAlarmRate_le C hM hn hv dec hmeas_dec γ,
    dad_missedDetectionRate_le C hM hn hv dec γ,
    dad_inclusiveErrorRate_le C hM v dec γ⟩

/-- Unconditional specialization of `thm_dad_ach_bound` to the canonical measurable ML decoder
`maxCorrDecoder C hM`. -/
theorem thm_dad_ach_bound_maxCorrDecoder {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (γ : ℝ) :
    falseAlarmRate v (dadDecisionRule C hM (maxCorrDecoder C hM) γ) ≤
        (M : ℝ) * qFunc (γ / √((n : ℝ) * (v : ℝ))) ∧
      missedDetectionRate C v (dadDecisionRule C hM (maxCorrDecoder C hM) γ) ≤
        1 - qFunc ((γ - (n : ℝ)) / √((n : ℝ) * (v : ℝ))) ∧
      inclusiveErrorRate C v (dadDecisionRule C hM (maxCorrDecoder C hM) γ) ≤
        missedDetectionRate C v (dadDecisionRule C hM (maxCorrDecoder C hM) γ) +
          syncCodewordErrorRate C v (maxCorrDecoder C hM) :=
  thm_dad_ach_bound C hM hn hv (maxCorrDecoder C hM) (measurableSet_maxCorrDecoder_eq C hM) γ

/-! ### 3. Threshold calibration and iterative code-size achievability bound -/

/-- The calibrated DAD correlation threshold
$\gamma = \sqrt{n v} \cdot Q^{-1}(\epsilon_{\mathrm{FA}} / M)$ chosen so that the DAD false-alarm
union bound equals $\epsilon_{\mathrm{FA}}$ (`main.tex`, line 418). -/
def dadCalibratedThreshold (n M : ℕ) (v : ℝ≥0) (εFA : ℝ) : ℝ :=
  √((n : ℝ) * (v : ℝ)) * qFuncInv (εFA / (M : ℝ))

/-- Definitional unfolding of `dadCalibratedThreshold`. -/
lemma dadCalibratedThreshold_def (n M : ℕ) (v : ℝ≥0) (εFA : ℝ) :
    dadCalibratedThreshold n M v εFA = √((n : ℝ) * (v : ℝ)) * qFuncInv (εFA / (M : ℝ)) := by
  rw [dadCalibratedThreshold]

/-- The residual synchronous decoding error budget
$\tilde{p}_e = \epsilon_{\mathrm{IE}} - 1 +
Q(Q^{-1}(\epsilon_{\mathrm{FA}} / M) - \sqrt{n / v})$
available after subtracting the calibrated DAD missed-detection bound from $\epsilon_{\mathrm{IE}}$
(`main.tex`, line 432). -/
def dadResidualErrorBudget (n M : ℕ) (v : ℝ≥0) (εFA εIE : ℝ) : ℝ :=
  εIE - 1 + qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ)))

/-- Definitional unfolding of `dadResidualErrorBudget`. -/
lemma dadResidualErrorBudget_def (n M : ℕ) (v : ℝ≥0) (εFA εIE : ℝ) :
    dadResidualErrorBudget n M v εFA εIE =
      εIE - 1 + qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ))) := by
  rw [dadResidualErrorBudget]

/-- The detection-limited maximum code size
$\lfloor \epsilon_{\mathrm{FA}} / Q(Q^{-1}(1 - \epsilon_{\mathrm{MD}}) + \sqrt{n / v}) \rfloor$
for calibrated DAD (`main.tex`, line 427). -/
def dadMaxDetectableCodeSize (n : ℕ) (v : ℝ≥0) (εFA εMD : ℝ) : ℕ :=
  ⌊εFA / qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ)))⌋₊

/-- Definitional unfolding of `dadMaxDetectableCodeSize`. -/
lemma dadMaxDetectableCodeSize_def (n : ℕ) (v : ℝ≥0) (εFA εMD : ℝ) :
    dadMaxDetectableCodeSize n v εFA εMD =
      ⌊εFA / qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ)))⌋₊ := by
  rw [dadMaxDetectableCodeSize]

/-- At the calibrated threshold `γ = dadCalibratedThreshold n M v εFA` with
$\epsilon_{\mathrm{FA}} / M \in (0, 1)$, the DAD false-alarm rate is guaranteed to satisfy
$P_{\mathrm{FA}} \le \epsilon_{\mathrm{FA}}$. -/
theorem dad_falseAlarmRate_calibrated_le {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (dec : (Fin n → ℝ) → Fin M)
    (hmeas_dec : ∀ m : Fin M, MeasurableSet {y | dec y = m})
    {εFA : ℝ} (hFA : εFA / (M : ℝ) ∈ Ioo 0 1) :
    falseAlarmRate v (dadDecisionRule C hM dec (dadCalibratedThreshold n M v εFA)) ≤ εFA := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : √((n : ℝ) * (v : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos hn_pos hv_pos)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine (dad_falseAlarmRate_le C hM hn hv dec hmeas_dec
    (dadCalibratedThreshold n M v εFA)).trans ?_
  rw [dadCalibratedThreshold_def, mul_div_cancel_left₀ _ hsqrt_ne,
    show qFunc (qFuncInv (εFA / (M : ℝ))) = εFA / (M : ℝ) from
      PaperLib.InformationTheory.qFunc_qInv hFA,
    mul_div_cancel₀ _ hM_ne]

/-- At the calibrated threshold `γ = dadCalibratedThreshold n M v εFA`, the DAD missed-detection
rate satisfies
$P_{\mathrm{MD}} \le 1 - Q(Q^{-1}(\epsilon_{\mathrm{FA}} / M) - \sqrt{n / v})$. -/
theorem dad_missedDetectionRate_calibrated_le {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (dec : (Fin n → ℝ) → Fin M) (εFA : ℝ) :
    missedDetectionRate C v (dadDecisionRule C hM dec (dadCalibratedThreshold n M v εFA)) ≤
      1 - qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsqrt_ne : √((n : ℝ) * (v : ℝ)) ≠ 0 := Real.sqrt_ne_zero'.mpr (mul_pos hn_pos hv_pos)
  refine (dad_missedDetectionRate_le C hM hn hv dec (dadCalibratedThreshold n M v εFA)).trans ?_
  have harg : (dadCalibratedThreshold n M v εFA - (n : ℝ)) / √((n : ℝ) * (v : ℝ)) =
      qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ)) := by
    rw [dadCalibratedThreshold_def, sub_div, mul_div_cancel_left₀ _ hsqrt_ne,
      Real.sqrt_mul hn_pos.le, Real.sqrt_div hn_pos.le, ← div_div, Real.div_sqrt]
  rw [harg]

/-- Exact equivalence between the calibrated DAD missed-detection requirement
$1 - Q(Q^{-1}(\epsilon_{\mathrm{FA}} / M) - \sqrt{n / v}) \le \epsilon_{\mathrm{MD}}$ and the
code-size inequality
$M \le \epsilon_{\mathrm{FA}} / Q(Q^{-1}(1 - \epsilon_{\mathrm{MD}}) + \sqrt{n / v})$. -/
theorem dad_codeSize_le_iff_calibrated_missedDetection {n M : ℕ} (hM : 0 < M)
    (v : ℝ≥0) {εFA εMD : ℝ} (hFA : εFA / (M : ℝ) ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1) :
    1 - qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ))) ≤ εMD ↔
      (M : ℝ) ≤ εFA / qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMD' : 1 - εMD ∈ Ioo 0 1 := ⟨by linarith [hMD.2], by linarith [hMD.1]⟩
  have hq_pos : 0 < qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ))) :=
    PaperLib.InformationTheory.qFunc_pos _
  constructor
  · intro hcal
    have h1 : qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ)) ≤ qFuncInv (1 - εMD) :=
      (PaperLib.InformationTheory.le_qInv_iff_of_mem_Ioo hMD').mpr (by linarith)
    have h2 : qFuncInv (εFA / (M : ℝ)) ≤ qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ)) := by
      linarith
    have h3 : qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ))) ≤ εFA / (M : ℝ) :=
      (PaperLib.InformationTheory.qInv_le_iff_of_mem_Ioo hFA).mp h2
    rw [le_div_iff₀ hq_pos, mul_comm]
    exact (le_div_iff₀ hM_pos).mp h3
  · intro hle
    have h3 : qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ))) ≤ εFA / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos, mul_comm]
      exact (le_div_iff₀ hq_pos).mp hle
    have h2 : qFuncInv (εFA / (M : ℝ)) ≤ qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ)) :=
      (PaperLib.InformationTheory.qInv_le_iff_of_mem_Ioo hFA).mpr h3
    have h1 : qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ)) ≤ qFuncInv (1 - εMD) := by
      linarith
    have hq : 1 - εMD ≤ qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ))) :=
      (PaperLib.InformationTheory.le_qInv_iff_of_mem_Ioo hMD').mp h1
    linarith

/-- **DAD Code-Size Bound under Calibrated Threshold**:
if $\epsilon_{\mathrm{FA}} / M \in (0, 1)$, $\epsilon_{\mathrm{MD}} \in (0, 1)$, and the calibrated
missed-detection bound satisfies
$1 - Q(Q^{-1}(\epsilon_{\mathrm{FA}} / M) - \sqrt{n / v}) \le \epsilon_{\mathrm{MD}}$, then
$M \le \epsilon_{\mathrm{FA}} / Q(Q^{-1}(1 - \epsilon_{\mathrm{MD}}) + \sqrt{n / v})$. -/
theorem dad_codeSize_le_of_calibrated_missedDetection {n M : ℕ} (hM : 0 < M)
    (v : ℝ≥0) {εFA εMD : ℝ} (hFA : εFA / (M : ℝ) ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1)
    (hcal : 1 - qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ))) ≤ εMD) :
    (M : ℝ) ≤ εFA / qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ))) :=
  (dad_codeSize_le_iff_calibrated_missedDetection hM v hFA hMD).mp hcal

/-- Natural-number floor form of `dad_codeSize_le_of_calibrated_missedDetection`:
$M \le \lfloor \epsilon_{\mathrm{FA}} / Q(Q^{-1}(1 - \epsilon_{\mathrm{MD}}) + \sqrt{n / v})
\rfloor$. -/
theorem dad_codeSize_le_floor_of_calibrated_missedDetection {n M : ℕ} (hM : 0 < M)
    (v : ℝ≥0) {εFA εMD : ℝ} (hFA : εFA / (M : ℝ) ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1)
    (hcal : 1 - qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ))) ≤ εMD) :
    M ≤ dadMaxDetectableCodeSize n v εFA εMD := by
  rw [dadMaxDetectableCodeSize_def]
  exact Nat.le_floor (dad_codeSize_le_of_calibrated_missedDetection hM v hFA hMD hcal)

/-- **Calibrated DAD Achievability for a Size-$M$ Synchronous Code** (`main.tex`, lines 425–433):
if $0 < M \le \mathrm{dadMaxDetectableCodeSize}\,n\,v\,\epsilon_{\mathrm{FA}}\,
\epsilon_{\mathrm{MD}}$ with $\epsilon_{\mathrm{FA}} / M \in (0, 1)$, $\epsilon_{\mathrm{MD}} \in
(0, 1)$, and a BPSK codebook `C : BPSKCodebook n M` with measurable decoder `dec` achieves
synchronous error rate $P_{\mathrm{CW}} \le \tilde{p}_e = \mathrm{dadResidualErrorBudget}\,n\,M\,v
\,\epsilon_{\mathrm{FA}}\,\epsilon_{\mathrm{IE}}$, then the calibrated DAD rule simultaneously
satisfies $P_{\mathrm{FA}} \le \epsilon_{\mathrm{FA}}$,
$P_{\mathrm{MD}} \le \epsilon_{\mathrm{MD}}$, and $P_{\mathrm{IE}} \le \epsilon_{\mathrm{IE}}$. -/
theorem dad_achievable_of_calibrated_syncError {n M : ℕ} (C : BPSKCodebook n M) (hM : 0 < M)
    (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0) (dec : (Fin n → ℝ) → Fin M)
    (hmeas_dec : ∀ m : Fin M, MeasurableSet {y | dec y = m})
    {εFA εMD εIE : ℝ} (hFA : εFA / (M : ℝ) ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1)
    (hM_det : M ≤ dadMaxDetectableCodeSize n v εFA εMD)
    (hCW : syncCodewordErrorRate C v dec ≤ dadResidualErrorBudget n M v εFA εIE) :
    let rule := dadDecisionRule C hM dec (dadCalibratedThreshold n M v εFA)
    falseAlarmRate v rule ≤ εFA ∧
      missedDetectionRate C v rule ≤ εMD ∧
      inclusiveErrorRate C v rule ≤ εIE := by
  intro rule
  have hFA_pos : 0 < εFA := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    exact (div_pos_iff_of_pos_right hM_pos).mp hFA.1
  have hq_pos : 0 < qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ))) :=
    PaperLib.InformationTheory.qFunc_pos _
  have hM_real : (M : ℝ) ≤ εFA / qFunc (qFuncInv (1 - εMD) + √((n : ℝ) / (v : ℝ))) := by
    rw [dadMaxDetectableCodeSize_def] at hM_det
    exact (Nat.le_floor_iff (div_nonneg hFA_pos.le hq_pos.le)).mp hM_det
  have hcal_MD : 1 - qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ))) ≤ εMD :=
    (dad_codeSize_le_iff_calibrated_missedDetection hM v hFA hMD).mpr hM_real
  have hPFA : falseAlarmRate v rule ≤ εFA :=
    dad_falseAlarmRate_calibrated_le C hM hn hv dec hmeas_dec hFA
  have hPMD_cal : missedDetectionRate C v rule ≤
      1 - qFunc (qFuncInv (εFA / (M : ℝ)) - √((n : ℝ) / (v : ℝ))) :=
    dad_missedDetectionRate_calibrated_le C hM hn hv dec εFA
  have hPMD : missedDetectionRate C v rule ≤ εMD := hPMD_cal.trans hcal_MD
  have hPIE : inclusiveErrorRate C v rule ≤ εIE := by
    have h1 := dad_inclusiveErrorRate_le C hM v dec (dadCalibratedThreshold n M v εFA)
    rw [dadResidualErrorBudget_def] at hCW
    linarith
  exact ⟨hPFA, hPMD, hPIE⟩

/-- Finite-set averaging lemma: for any finite set `T` of size at least $M > 0$ and real-valued
weight function `e`, there exists a subset `s ⊆ T` of cardinality `M` whose average weight does not
exceed the average weight over `T`. -/
private theorem exists_subset_card_eq_avg_le {α : Type*} (e : α → ℝ) {M : ℕ}
    (hM : 0 < M) :
    ∀ (d : ℕ) (T : Finset α), T.card = M + d →
      ∃ s ⊆ T, s.card = M ∧ (∑ x ∈ s, e x) / (M : ℝ) ≤ (∑ x ∈ T, e x) / (T.card : ℝ) := by
  classical
  intro d
  induction d with
  | zero =>
    intro T hT
    refine ⟨T, Subset.rfl, hT, ?_⟩
    rw [hT, Nat.add_zero]
  | succ d ih =>
    intro T hT
    have hT_pos : 0 < T.card := by omega
    have hT_ne : T.Nonempty := Finset.card_pos.mp hT_pos
    obtain ⟨a, haT, hmax⟩ := Finset.exists_max_image T e hT_ne
    let T' := T.erase a
    have hT'_card : T'.card = M + d := by
      rw [Finset.card_erase_of_mem haT, hT]
      omega
    obtain ⟨s, hsT', hs_card, hs_avg⟩ := ih T' hT'_card
    refine ⟨s, hsT'.trans (Finset.erase_subset a T), hs_card, hs_avg.trans ?_⟩
    have hT'_pos : (0 : ℝ) < (T'.card : ℝ) := by
      have : 0 < T'.card := by omega
      exact_mod_cast this
    have hT_posR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT_pos
    rw [div_le_div_iff₀ hT'_pos hT_posR]
    have hsum_eq : ∑ x ∈ T, e x = (∑ x ∈ T', e x) + e a := by
      rw [← Finset.add_sum_erase T e haT, add_comm]
    have hsum_le : ∑ x ∈ T', e x ≤ (T'.card : ℝ) * e a := by
      calc ∑ x ∈ T', e x
          ≤ ∑ _x ∈ T', e a := Finset.sum_le_sum fun x hx ↦ hmax x (Finset.mem_of_mem_erase hx)
        _ = (T'.card : ℝ) * e a := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_eq : (T.card : ℝ) = (T'.card : ℝ) + 1 := by
      have : T.card = T'.card + 1 := by omega
      exact_mod_cast this
    rw [hsum_eq, hcard_eq]
    nlinarith

/-- **Subcodebook Expurgation / Averaging Lemma**:
given any BPSK codebook `CStar : BPSKCodebook n MStar` with measurable synchronous decoder
`decStar` and any target code size $0 < M \le M^*$, there exist a subcodebook
`C : BPSKCodebook n M` (injective whenever `CStar.codewords` is injective) and a measurable
synchronous decoder `dec : (Fin n → ℝ) → Fin M` whose synchronous codeword error rate does not
exceed that of `(CStar, decStar)`. -/
theorem exists_subcodebook_syncCodewordErrorRate_le {n M MStar : ℕ}
    (CStar : BPSKCodebook n MStar) (v : ℝ≥0) (decStar : (Fin n → ℝ) → Fin MStar)
    (hmeasStar : ∀ m : Fin MStar, MeasurableSet {y | decStar y = m})
    (hM : 0 < M) (hMMStar : M ≤ MStar) :
    ∃ (C : BPSKCodebook n M) (dec : (Fin n → ℝ) → Fin M),
      (∀ m : Fin M, MeasurableSet {y | dec y = m}) ∧
      (Function.Injective CStar.codewords → Function.Injective C.codewords) ∧
      syncCodewordErrorRate C v dec ≤ syncCodewordErrorRate CStar v decStar := by
  classical
  let e : Fin MStar → ℝ := fun m ↦ (awgnLaw (CStar.codewords m) v).real {y | decStar y ≠ m}
  have hcard : (Finset.univ : Finset (Fin MStar)).card = M + (MStar - M) := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, _, hs_card, hs_avg⟩ :=
    exists_subset_card_eq_avg_le e hM (MStar - M) (Finset.univ : Finset (Fin MStar)) hcard
  let equiv : s ≃ Fin M := s.equivFinOfCardEq hs_card
  let emb : Fin M → Fin MStar := fun j ↦ (equiv.symm j).1
  have hemb_mem : ∀ j : Fin M, emb j ∈ s := fun j ↦ (equiv.symm j).2
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦
    equiv.symm.injective (Subtype.ext h)
  let C : BPSKCodebook n M :=
    { codewords := fun j ↦ CStar.codewords (emb j)
      isBPSK := fun j ↦ CStar.isBPSK (emb j) }
  let j0 : Fin M := ⟨0, hM⟩
  let dec : (Fin n → ℝ) → Fin M := fun y ↦
    if h : decStar y ∈ s then equiv ⟨decStar y, h⟩ else j0
  refine ⟨C, dec, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = j0
    · subst hj
      have hset : {y : Fin n → ℝ | dec y = j0} =
          {y | decStar y = emb j0} ∪ (⋃ m ∈ s, {y | decStar y = m})ᶜ := by
        ext y
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion, exists_prop, dec]
        by_cases hy : decStar y ∈ s
        · simp only [hy, ↓reduceDIte, not_exists, not_and]
          constructor
          · intro h
            left
            have hsub : (⟨decStar y, hy⟩ : s) = equiv.symm j0 := by
              rw [← h, Equiv.symm_apply_apply]
            exact congrArg Subtype.val hsub
          · rintro (h | h)
            · have hsub : (⟨decStar y, hy⟩ : s) = equiv.symm j0 := Subtype.ext h
              rw [hsub, Equiv.apply_symm_apply]
            · exact (h (decStar y) hy rfl).elim
        · simp only [hy, ↓reduceDIte, true_iff]
          right
          intro ⟨m, hm, hmy⟩
          exact hy (hmy ▸ hm)
      rw [hset]
      exact (hmeasStar (emb j0)).union (Finset.measurableSet_biUnion s fun m _ ↦ hmeasStar m).compl
    · have hset : {y : Fin n → ℝ | dec y = j} = {y | decStar y = emb j} := by
        ext y
        simp only [mem_ofPred_eq, dec]
        by_cases hy : decStar y ∈ s
        · simp only [hy, ↓reduceDIte]
          constructor
          · intro h
            have hsub : (⟨decStar y, hy⟩ : s) = equiv.symm j := by
              rw [← h, Equiv.symm_apply_apply]
            exact congrArg Subtype.val hsub
          · intro h
            have hsub : (⟨decStar y, hy⟩ : s) = equiv.symm j := Subtype.ext h
            rw [hsub, Equiv.apply_symm_apply]
        · simp only [hy, ↓reduceDIte, Ne.symm hj, false_iff]
          intro h
          exact hy (h ▸ hemb_mem j)
      rw [hset]
      exact hmeasStar (emb j)
  · intro hinj j₁ j₂ h
    exact hemb_inj (hinj h)
  · have hstep : syncCodewordErrorRate C v dec ≤ (∑ j : Fin M, e (emb j)) / (M : ℝ) := by
      rw [syncCodewordErrorRate_def]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg M)
      refine measureReal_mono fun y hy ↦ ?_
      simp only [mem_ofPred_eq, ne_eq] at hy ⊢
      intro heq
      apply hy
      have hmem : decStar y ∈ s := heq ▸ hemb_mem j
      simp only [dec, hmem, ↓reduceDIte]
      have hsub : (⟨decStar y, hmem⟩ : s) = equiv.symm j := Subtype.ext heq
      rw [hsub, Equiv.apply_symm_apply]
    have hsum_bij : (∑ j : Fin M, e (emb j)) = ∑ m ∈ s, e m := by
      refine Finset.sum_bij (fun j _ ↦ emb j) (fun j _ ↦ hemb_mem j)
        (fun j₁ _ j₂ _ h ↦ hemb_inj h) (fun m hm ↦ ⟨equiv ⟨m, hm⟩, Finset.mem_univ _, ?_⟩)
        (fun _ _ ↦ rfl)
      simp [emb]
    rw [hsum_bij] at hstep
    have huniv_card : ((Finset.univ : Finset (Fin MStar)).card : ℝ) = (MStar : ℝ) := by
      simp
    rw [huniv_card] at hs_avg
    exact hstep.trans (by simpa [syncCodewordErrorRate_def, e] using hs_avg)

/-- **Iterative Code-Size Achievability Bound for DAD** (`main.tex`, lines 425–433):
if $0 < M \le \min\{\lfloor \epsilon_{\mathrm{FA}} / Q(Q^{-1}(1 - \epsilon_{\mathrm{MD}}) +
\sqrt{n / v}) \rfloor, M^*\}$ with $\epsilon_{\mathrm{FA}} / M \in (0, 1)$,
$\epsilon_{\mathrm{MD}} \in (0, 1)$, and there exists a synchronous BPSK code `(CStar, decStar)`
of size $M^*$ achieving synchronous error rate at most
$\tilde{p}_e = \epsilon_{\mathrm{IE}} - 1 + Q(Q^{-1}(\epsilon_{\mathrm{FA}} / M) - \sqrt{n / v})$,
then there exist a BPSK codebook `C : BPSKCodebook n M` (injective whenever `CStar.codewords` is
injective) and a measurable decoder `dec` such that the calibrated DAD decision rule simultaneously
satisfies $P_{\mathrm{FA}} \le \epsilon_{\mathrm{FA}}$,
$P_{\mathrm{MD}} \le \epsilon_{\mathrm{MD}}$, and $P_{\mathrm{IE}} \le \epsilon_{\mathrm{IE}}$. -/
theorem exists_dad_achievable_of_codeSize_le_min {n M MStar : ℕ}
    (CStar : BPSKCodebook n MStar) (hM : 0 < M) (hn : n ≠ 0) {v : ℝ≥0} (hv : v ≠ 0)
    (decStar : (Fin n → ℝ) → Fin MStar)
    (hmeasStar : ∀ m : Fin MStar, MeasurableSet {y | decStar y = m})
    {εFA εMD εIE : ℝ} (hFA : εFA / (M : ℝ) ∈ Ioo 0 1) (hMD : εMD ∈ Ioo 0 1)
    (hM_min : M ≤ min (dadMaxDetectableCodeSize n v εFA εMD) MStar)
    (hCW : syncCodewordErrorRate CStar v decStar ≤ dadResidualErrorBudget n M v εFA εIE) :
    ∃ (C : BPSKCodebook n M) (dec : (Fin n → ℝ) → Fin M),
      (∀ m : Fin M, MeasurableSet {y | dec y = m}) ∧
      (Function.Injective CStar.codewords → Function.Injective C.codewords) ∧
      falseAlarmRate v (dadDecisionRule C hM dec (dadCalibratedThreshold n M v εFA)) ≤ εFA ∧
      missedDetectionRate C v (dadDecisionRule C hM dec (dadCalibratedThreshold n M v εFA)) ≤
        εMD ∧
      inclusiveErrorRate C v (dadDecisionRule C hM dec (dadCalibratedThreshold n M v εFA)) ≤
        εIE := by
  have hM_det : M ≤ dadMaxDetectableCodeSize n v εFA εMD := (le_min_iff.mp hM_min).1
  have hMMStar : M ≤ MStar := (le_min_iff.mp hM_min).2
  obtain ⟨C, dec, hmeas, hinj, hsync⟩ :=
    exists_subcodebook_syncCodewordErrorRate_le CStar v decStar hmeasStar hM hMMStar
  obtain ⟨hPFA, hPMD, hPIE⟩ :=
    dad_achievable_of_calibrated_syncError C hM hn hv dec hmeas hFA hMD hM_det (hsync.trans hCW)
  exact ⟨C, dec, hmeas, hinj, hPFA, hPMD, hPIE⟩

end Papers.arxiv_2409_01119
