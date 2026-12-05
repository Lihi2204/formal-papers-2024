module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamine Diop, Marc Plantevit, Arnaud Soulet,
   "RPS: A Generic Reservoir Patterns Sampler", arXiv:2411.00074 (v1),
   https://arxiv.org/abs/2411.00074. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00074.Patterns
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Utilities, Streams, Temporal Damping, and Global Utility Measures

Formalizes weighted and unweighted stream instances, norm-based utility functions (`def:HUI`),
interestingness utility measures (`tex/problem.tex:43-45`), data streams with strictly increasing
timestamps, temporal damping $\nabla_\varepsilon(t_n, t_i) = e^{-(t_n - t_i)\varepsilon}$,
global utility measures (`def:patGlobUtil` and `def:patGlobUtilunderTemporalBias`), Table 3
measures (`tab:summary`), Example 1 (`tab:toy_seq`, `tab:toy_wItemset`), and the target
distribution (`Problem Definition`).

## Main declarations

* `Papers.arxiv_2411_00074.WeightedItemset`, `Papers.arxiv_2411_00074.StreamInstance`,
  `Papers.arxiv_2411_00074.StreamInstance.unitUtility` — transaction utility $U(\varphi, \gamma)$.
* `Papers.arxiv_2411_00074.NormUtility`, `Papers.arxiv_2411_00074.NormUtility.measure` —
  norm-based utilities (`freq`, `area`, `decay`, `minNorm`, `maxNorm`, `invArea`, `interval`).
* `Papers.arxiv_2411_00074.Batch`, `Papers.arxiv_2411_00074.TimedBatch`,
  `Papers.arxiv_2411_00074.DataStream` — stream batches and mined language
  $\mathcal{L}(\mathcal{D})$.
* `Papers.arxiv_2411_00074.damping`, `Papers.arxiv_2411_00074.globalUtilityDamped`,
  `Papers.arxiv_2411_00074.targetPatternProb` — temporal damping and target distribution.
* `Papers.arxiv_2411_00074.example_toy_seq`, `Papers.arxiv_2411_00074.example_toy_wItemset` —
  Example 1 calculations (noting the `tab:toy_seq` row-label typo for $G_{area}^{0.1}$).

## Source correspondence

* `tex/problem.tex:19-78` — Data stream, Frequency, Definition 2 (`def:HUI`), Norm-based utility
  measure, Definition 4 (`def:patGlobUtil`), Damping function, Definition 6
  (`def:patGlobUtilunderTemporalBias`).
* `tex/problem.tex:79-160` — Example 1 (`tab:toy_seq`, `tab:toy_wItemset`), Table `tab:summary`,
  and Problem Definition.

## Formalization Notes

* `tex/problem.tex:96` (`tab:toy_seq`): the row labeled `$G_{freq}^{0.1}(\langle\{A\}\{C\}\rangle,
  \mathcal{D})$` computes `4 * exp (-0.1) ≈ 3.6`, which is `$G_{area}^{0.1}$` rather than
  `$G_{freq}^{0.1} = 2 * exp (-0.1)$`. Both values are proved in `example_toy_seq`.
-/

public section

namespace Papers.arxiv_2411_00074

section Instances

variable {ι : Type*}

/-- A weighted itemset transaction $\gamma \in \mathcal{L}_I$, associating a strictly positive
real weight to each item in its support (`tex/problem.tex:10`). -/
structure WeightedItemset (ι : Type*) where
  /-- Underlying non-empty itemset. -/
  itemset : Itemset ι
  /-- Item weight function $w(e, \gamma)$. -/
  weight : ι → ℝ
  /-- Every item in the transaction has strictly positive utility weight. -/
  weight_pos : ∀ e ∈ itemset.support, 0 < weight e

/-- Underlying length-1 pattern $\langle X \rangle$ of a weighted itemset transaction. -/
def WeightedItemset.toPattern (tx : WeightedItemset ι) : Pattern ι :=
  Pattern.singleton tx.itemset

lemma WeightedItemset.toPattern_def (tx : WeightedItemset ι) :
    tx.toPattern = Pattern.singleton tx.itemset := by
  rw [WeightedItemset.toPattern]

/-- An instance $\gamma$ in a stream batch: either an unweighted itemset/sequence pattern
($\mathcal{L}_I$ or $\mathcal{L}_S$) or a weighted itemset transaction
(`tex/problem.tex:7-10, 39`). -/
inductive StreamInstance (ι : Type*) where
  | unweighted (pattern : Pattern ι) : StreamInstance ι
  | weighted (tx : WeightedItemset ι) : StreamInstance ι

/-- Underlying structured pattern of a stream instance. -/
def StreamInstance.toPattern : StreamInstance ι → Pattern ι
  | .unweighted γ => γ
  | .weighted tx => tx.toPattern

@[simp]
lemma StreamInstance.toPattern_unweighted (γ : Pattern ι) :
    (StreamInstance.unweighted γ).toPattern = γ := by
  rw [StreamInstance.toPattern]

@[simp]
lemma StreamInstance.toPattern_weighted (tx : WeightedItemset ι) :
    (StreamInstance.weighted tx).toPattern = Pattern.singleton tx.itemset := by
  rw [StreamInstance.toPattern, WeightedItemset.toPattern_def]

/-- Transaction-level pattern utility $U(\varphi, \gamma)$ (`tex/problem.tex:39`):
`0` if $\varphi \not\preceq \gamma$, `1` for unweighted instances when $\varphi \preceq \gamma$,
and $\sum_{e \in \varphi} w(e, \gamma)$ for weighted itemsets when $\varphi \subseteq \gamma$. -/
noncomputable def StreamInstance.unitUtility [DecidableEq ι]
    (φ : Pattern ι) (γ : StreamInstance ι) : ℝ :=
  match γ with
  | .unweighted p => if φ ≤ p then 1 else 0
  | .weighted tx =>
    if φ ≤ Pattern.singleton tx.itemset then
      ∑ e ∈ (φ.toList.head φ.ne_nil).support, tx.weight e
    else 0

@[simp]
lemma StreamInstance.unitUtility_unweighted [DecidableEq ι]
    (φ γ : Pattern ι) :
    (StreamInstance.unweighted γ).unitUtility φ = if φ ≤ γ then 1 else 0 := by
  rw [StreamInstance.unitUtility]

@[simp]
lemma StreamInstance.unitUtility_weighted [DecidableEq ι]
    (φ : Pattern ι) (tx : WeightedItemset ι) :
    (StreamInstance.weighted tx).unitUtility φ =
      if φ ≤ Pattern.singleton tx.itemset then
        ∑ e ∈ (φ.toList.head φ.ne_nil).support, tx.weight e
      else 0 := by
  rw [StreamInstance.unitUtility]

@[simp]
lemma StreamInstance.unitUtility_eq_zero_of_not_le [DecidableEq ι]
    {φ : Pattern ι} {γ : StreamInstance ι} (h : ¬ φ ≤ γ.toPattern) :
    γ.unitUtility φ = 0 := by
  cases γ with
  | unweighted p =>
    rw [toPattern_unweighted] at h
    simp [h]
  | weighted tx =>
    rw [toPattern_weighted] at h
    simp [h]

lemma StreamInstance.unitUtility_unweighted_of_le [DecidableEq ι]
    {φ γ : Pattern ι} (h : φ ≤ γ) :
    (StreamInstance.unweighted γ).unitUtility φ = 1 := by
  simp [h]

private lemma pattern_le_singleton_iff {φ : Pattern ι} {X : Itemset ι} :
    φ ≤ Pattern.singleton X ↔ ∃ Y : Itemset ι, φ.toList = [Y] ∧ Y ≤ X := by
  rw [Pattern.le_def, Pattern.toList_singleton]
  constructor
  · intro h
    obtain ⟨Y, L, hL⟩ := List.exists_cons_of_ne_nil φ.ne_nil
    rw [hL] at h
    cases h with
    | cons hYX hL' =>
      cases L with
      | nil => exact ⟨Y, hL, hYX⟩
      | cons Z L'' => exact absurd hL' (not_patternLeList_cons_nil Z L'')
    | skip _ h => exact absurd h (not_patternLeList_cons_nil Y L)
  · rintro ⟨Y, hφ, hYX⟩
    rw [hφ]
    exact .cons hYX (.nil [])

lemma StreamInstance.unitUtility_weighted_singleton [DecidableEq ι]
    {Y : Itemset ι} {tx : WeightedItemset ι} (h : Y ≤ tx.itemset) :
    (StreamInstance.weighted tx).unitUtility (Pattern.singleton Y) =
      ∑ e ∈ Y.support, tx.weight e := by
  have hle : Pattern.singleton Y ≤ Pattern.singleton tx.itemset :=
    pattern_le_singleton_iff.2 ⟨Y, Pattern.toList_singleton Y, h⟩
  simp [hle]

lemma StreamInstance.unitUtility_pos_of_le [DecidableEq ι]
    {φ : Pattern ι} {γ : StreamInstance ι} (h : φ ≤ γ.toPattern) :
    0 < γ.unitUtility φ := by
  cases γ with
  | unweighted γ =>
    rw [toPattern_unweighted] at h
    simp [h]
  | weighted tx =>
    rw [toPattern_weighted] at h
    obtain ⟨Y, hφ, hYX⟩ := pattern_le_singleton_iff.1 h
    simp only [unitUtility_weighted, h, ↓reduceIte]
    have hhead : φ.toList.head φ.ne_nil = Y := by
      have aux : ∀ (L : List (Itemset ι)) (hne : L ≠ []), L = [Y] → L.head hne = Y := by
        rintro _ _ rfl
        rfl
      exact aux φ.toList φ.ne_nil hφ
    rw [hhead]
    exact Finset.sum_pos (fun e he ↦ tx.weight_pos e (hYX he)) Y.nonempty

lemma StreamInstance.unitUtility_nonneg [DecidableEq ι]
    (φ : Pattern ι) (γ : StreamInstance ι) : 0 ≤ γ.unitUtility φ := by
  by_cases h : φ ≤ γ.toPattern
  · exact (unitUtility_pos_of_le h).le
  · simp [h]

end Instances

section NormUtility

/-- A non-negative norm-based utility function (`def:HUI`, `tex/problem.tex:29-32`), assigning
$F_m(\varphi) = f_m(\|\varphi\|)$ solely from the pattern norm $\|\varphi\|$. -/
structure NormUtility where
  /-- Underlying norm-valued factor $f_m : \mathbb{N} \to \mathbb{R}$. -/
  eval : ℕ → ℝ
  /-- Utility factors are non-negative on all pattern norms. -/
  eval_nonneg : ∀ ℓ : ℕ, 0 ≤ eval ℓ

/-- Evaluating $F_m(\varphi) = f_m(\|\varphi\|)$ on a pattern (`def:HUI`). -/
def NormUtility.apply {ι : Type*} (m : NormUtility) (φ : Pattern ι) : ℝ :=
  m.eval φ.norm

lemma NormUtility.apply_def {ι : Type*} (m : NormUtility) (φ : Pattern ι) :
    m.apply φ = m.eval φ.norm := by rw [NormUtility.apply]

lemma NormUtility.apply_nonneg {ι : Type*} (m : NormUtility) (φ : Pattern ι) :
    0 ≤ m.apply φ :=
  m.eval_nonneg φ.norm

/-- Pointwise product of two norm-based utilities (`tex/problem.tex:124`). -/
def NormUtility.mul (m₁ m₂ : NormUtility) : NormUtility where
  eval ℓ := m₁.eval ℓ * m₂.eval ℓ
  eval_nonneg ℓ := mul_nonneg (m₁.eval_nonneg ℓ) (m₂.eval_nonneg ℓ)

@[simp]
lemma NormUtility.mul_eval (m₁ m₂ : NormUtility) (ℓ : ℕ) :
    (m₁.mul m₂).eval ℓ = m₁.eval ℓ * m₂.eval ℓ := by rw [NormUtility.mul]

/-- Frequency utility `F_freq(φ) = 1` (`tab:summary`). -/
def NormUtility.freq : NormUtility where
  eval _ := 1
  eval_nonneg _ := zero_le_one

@[simp]
lemma NormUtility.freq_eval (ℓ : ℕ) : NormUtility.freq.eval ℓ = 1 := by
  rw [NormUtility.freq]

/-- Area utility `F_area(φ) = ‖φ‖` (`tab:summary`). -/
def NormUtility.area : NormUtility where
  eval ℓ := (ℓ : ℝ)
  eval_nonneg ℓ := Nat.cast_nonneg ℓ

@[simp]
lemma NormUtility.area_eval (ℓ : ℕ) : NormUtility.area.eval ℓ = (ℓ : ℝ) := by
  rw [NormUtility.area]

/-- Exponential decay utility `F_decay(φ) = α ^ ‖φ‖` (`tex/problem.tex:36`, `tab:summary`). -/
def NormUtility.decay (α : ℝ) (hα : 0 ≤ α) : NormUtility where
  eval ℓ := α ^ ℓ
  eval_nonneg ℓ := pow_nonneg hα ℓ

@[simp]
lemma NormUtility.decay_eval (α : ℝ) (hα : 0 ≤ α) (ℓ : ℕ) :
    (NormUtility.decay α hα).eval ℓ = α ^ ℓ := by rw [NormUtility.decay]

/-- Minimum-norm constraint utility `1` if `μ ≤ ‖φ‖` else `0` (`tex/problem.tex:36`). -/
def NormUtility.minNorm (μ : ℕ) : NormUtility where
  eval ℓ := if μ ≤ ℓ then 1 else 0
  eval_nonneg ℓ := by split_ifs <;> norm_num

@[simp]
lemma NormUtility.minNorm_eval (μ ℓ : ℕ) :
    (NormUtility.minNorm μ).eval ℓ = if μ ≤ ℓ then 1 else 0 := by rw [NormUtility.minNorm]

/-- Maximum-norm constraint utility `1` if `‖φ‖ ≤ M` else `0` (`tex/problem.tex:36`). -/
def NormUtility.maxNorm (M : ℕ) : NormUtility where
  eval ℓ := if ℓ ≤ M then 1 else 0
  eval_nonneg ℓ := by split_ifs <;> norm_num

@[simp]
lemma NormUtility.maxNorm_eval (M ℓ : ℕ) :
    (NormUtility.maxNorm M).eval ℓ = if ℓ ≤ M then 1 else 0 := by rw [NormUtility.maxNorm]

/-- Inverse-area utility `F_{area⁻¹}(φ) = 1 / ‖φ‖`, inducing high average utility `haui`
(`tex/problem.tex:36`, `tab:summary`). -/
noncomputable def NormUtility.invArea : NormUtility where
  eval ℓ := (ℓ : ℝ)⁻¹
  eval_nonneg ℓ := inv_nonneg.2 (Nat.cast_nonneg ℓ)

@[simp]
lemma NormUtility.invArea_eval (ℓ : ℕ) :
    NormUtility.invArea.eval ℓ = (ℓ : ℝ)⁻¹ := by rw [NormUtility.invArea]

/-- Interval norm-constrained measure `m × (≥ μ) × (≤ M)` (`tab:summary`, last column). -/
def NormUtility.interval (m : NormUtility) (μ M : ℕ) : NormUtility :=
  (m.mul (NormUtility.minNorm μ)).mul (NormUtility.maxNorm M)

lemma NormUtility.interval_def (m : NormUtility) (μ M : ℕ) :
    m.interval μ M = (m.mul (NormUtility.minNorm μ)).mul (NormUtility.maxNorm M) := by
  rw [NormUtility.interval]

@[simp]
lemma NormUtility.interval_eval (m : NormUtility) (μ M ℓ : ℕ) :
    (m.interval μ M).eval ℓ =
      m.eval ℓ * (if μ ≤ ℓ then 1 else 0) * (if ℓ ≤ M then 1 else 0) := by
  rw [NormUtility.interval_def]
  simp

/-- Norm-based utility measure `m(φ, γ) = U(φ, γ) * F_m(φ)` (`tex/problem.tex:43-45`). -/
noncomputable def NormUtility.measure {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (φ : Pattern ι) (γ : StreamInstance ι) : ℝ :=
  γ.unitUtility φ * m.apply φ

lemma NormUtility.measure_def {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (φ : Pattern ι) (γ : StreamInstance ι) :
    m.measure φ γ = γ.unitUtility φ * m.apply φ := by rw [NormUtility.measure]

lemma NormUtility.measure_nonneg {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (φ : Pattern ι) (γ : StreamInstance ι) :
    0 ≤ m.measure φ γ :=
  mul_nonneg (γ.unitUtility_nonneg φ) (m.apply_nonneg φ)

@[simp]
lemma NormUtility.measure_eq_zero_of_not_le {ι : Type*} [DecidableEq ι]
    (m : NormUtility) {φ : Pattern ι} {γ : StreamInstance ι} (h : ¬ φ ≤ γ.toPattern) :
    m.measure φ γ = 0 := by
  simp [measure_def, h]

theorem NormUtility.measure_freq_unweighted {ι : Type*} [DecidableEq ι]
    {φ γ : Pattern ι} (h : φ ≤ γ) :
    NormUtility.freq.measure φ (.unweighted γ) = 1 := by
  simp [measure_def, apply_def, h]

theorem NormUtility.measure_area_unweighted {ι : Type*} [DecidableEq ι]
    {φ γ : Pattern ι} (h : φ ≤ γ) :
    NormUtility.area.measure φ (.unweighted γ) = (φ.norm : ℝ) := by
  simp [measure_def, apply_def, h]

theorem NormUtility.measure_decay_unweighted {ι : Type*} [DecidableEq ι]
    (α : ℝ) (hα : 0 ≤ α) {φ γ : Pattern ι} (h : φ ≤ γ) :
    (NormUtility.decay α hα).measure φ (.unweighted γ) = α ^ φ.norm := by
  simp [measure_def, apply_def, h]

theorem NormUtility.measure_hui_weighted {ι : Type*} [DecidableEq ι]
    (φ : Pattern ι) (tx : WeightedItemset ι) :
    NormUtility.freq.measure φ (.weighted tx) = (StreamInstance.weighted tx).unitUtility φ := by
  simp [measure_def, apply_def]

theorem NormUtility.measure_haui_weighted {ι : Type*} [DecidableEq ι]
    (φ : Pattern ι) (tx : WeightedItemset ι) :
    NormUtility.invArea.measure φ (.weighted tx) =
      (StreamInstance.weighted tx).unitUtility φ / (φ.norm : ℝ) := by
  simp [measure_def, apply_def, div_eq_mul_inv]

theorem NormUtility.measure_interval_eq_zero_of_not_mem {ι : Type*} [DecidableEq ι]
    (m : NormUtility) {μ M : ℕ} {φ : Pattern ι} (γ : StreamInstance ι)
    (h : φ.norm < μ ∨ M < φ.norm) :
    (m.interval μ M).measure φ γ = 0 := by
  rw [measure_def, apply_def, interval]
  simp only [mul_eval, minNorm_eval, maxNorm_eval]
  rcases h with hlt | hgt
  · have hnot : ¬ μ ≤ φ.norm := not_le.2 hlt
    simp [hnot]
  · have hnot : ¬ φ.norm ≤ M := not_le.2 hgt
    simp [hnot]

end NormUtility

section StreamsAndGlobalUtility

variable {ι : Type*}

/-- A batch of stream instances arriving at the same timestamp (`tex/problem.tex:20`). -/
abbrev Batch (ι : Type*) := List (StreamInstance ι)

/-- Finite set of all patterns $\mathcal{L}(\mathbf{B})$ mineable from a batch `B`. -/
def Batch.patterns [DecidableEq ι] (B : Batch ι) : Finset (Pattern ι) :=
  (Finset.univ : Finset (Fin B.length)).biUnion fun i ↦ subpatterns B[i].toPattern

@[simp]
lemma Batch.mem_patterns_iff [DecidableEq ι] {φ : Pattern ι} {B : Batch ι} :
    φ ∈ B.patterns ↔ ∃ i : Fin B.length, φ ≤ B[i].toPattern := by
  simp [Batch.patterns]

/-- A batch paired with its arrival timestamp (`tex/problem.tex:20`). -/
structure TimedBatch (ι : Type*) where
  /-- Arrival timestamp $t_j$. -/
  time : ℝ
  /-- Finite batch of instances $\mathbf{B}_j$. -/
  batch : Batch ι

/-- A data stream $\mathcal{D} = \langle (t_1, \mathbf{B}_1), \dots, (t_n, \mathbf{B}_n) \rangle$
with strictly increasing timestamps (`tex/problem.tex:20`). -/
structure DataStream (ι : Type*) where
  /-- Ordered sequence of timed batches. -/
  batches : List (TimedBatch ι)
  /-- Timestamps are strictly increasing: $t_j < t_{j+1}$. -/
  strictMono_time : StrictMono (fun i : Fin batches.length ↦ batches[i].time)

/-- Prefix stream consisting of the first `n` timed batches of `D`. -/
def DataStream.take (D : DataStream ι) (n : ℕ) : DataStream ι where
  batches := D.batches.take n
  strictMono_time a b hab := by
    have ha : (a : ℕ) < D.batches.length :=
      lt_of_lt_of_le a.isLt (List.length_take_le' _ _)
    have hb : (b : ℕ) < D.batches.length :=
      lt_of_lt_of_le b.isLt (List.length_take_le' _ _)
    have hlt : (⟨a.1, ha⟩ : Fin D.batches.length) < ⟨b.1, hb⟩ := hab
    have hmono := D.strictMono_time hlt
    simpa [List.getElem_take] using hmono

@[simp]
lemma DataStream.take_batches (D : DataStream ι) (n : ℕ) :
    (D.take n).batches = D.batches.take n := by
  rw [DataStream.take]

/-- Last timestamp $t_n$ of a non-empty data stream `D`. -/
def DataStream.lastTime (D : DataStream ι) (hne : D.batches ≠ []) : ℝ :=
  (D.batches.getLast hne).time

lemma DataStream.lastTime_def (D : DataStream ι) (hne : D.batches ≠ []) :
    D.lastTime hne = (D.batches.getLast hne).time := by
  rw [DataStream.lastTime]

/-- Finite pattern language $\mathcal{L}(\mathcal{D})$ mined from stream `D`
(`tex/problem.tex:20`). -/
def DataStream.language [DecidableEq ι] (D : DataStream ι) : Finset (Pattern ι) :=
  (Finset.univ : Finset (Fin D.batches.length)).biUnion fun i ↦ D.batches[i].batch.patterns

@[simp]
lemma DataStream.mem_language_iff [DecidableEq ι] {φ : Pattern ι} {D : DataStream ι} :
    φ ∈ D.language ↔
      ∃ (i : Fin D.batches.length) (j : Fin D.batches[i].batch.length),
        φ ≤ D.batches[i].batch[j].toPattern := by
  simp [DataStream.language]

/-- Number of supporting instances of `φ` in a single batch `B`. -/
def batchFreq [DecidableEq ι] (φ : Pattern ι) (B : Batch ι) : ℕ :=
  (B.filter (fun γ ↦ decide (φ ≤ γ.toPattern))).length

lemma batchFreq_eq_sum [DecidableEq ι] (φ : Pattern ι) (B : Batch ι) :
    (batchFreq φ B : ℝ) = ∑ j : Fin B.length, if φ ≤ B[j].toPattern then (1 : ℝ) else 0 := by
  rw [batchFreq]
  induction B with
  | nil => simp
  | cons γ B ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    by_cases h : φ ≤ γ.toPattern
    · simp only [List.filter_cons, decide_eq_true_eq, h, ↓reduceIte, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      simp [h, ih]
      ring
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp [h, ih]

/-- Frequency $\mathrm{freq}(\varphi, \mathcal{D})$ of `φ` across all batches of `D`
(`tex/problem.tex:22-24`). -/
def frequency [DecidableEq ι] (φ : Pattern ι) (D : DataStream ι) : ℕ :=
  ∑ i : Fin D.batches.length, batchFreq φ D.batches[i].batch

lemma frequency_def [DecidableEq ι] (φ : Pattern ι) (D : DataStream ι) :
    frequency φ D = ∑ i : Fin D.batches.length, batchFreq φ D.batches[i].batch := by
  rw [frequency]

/-- Weight $\omega_m(\gamma) = \sum_{\varphi \preceq \gamma} m(\varphi, \gamma)$ of instance
`γ` (`tex/contribution.tex:158`). -/
noncomputable def instanceWeight [DecidableEq ι]
    (m : NormUtility) (γ : StreamInstance ι) : ℝ :=
  ∑ φ ∈ subpatterns γ.toPattern, m.measure φ γ

lemma instanceWeight_def [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι) :
    instanceWeight m γ = ∑ φ ∈ subpatterns γ.toPattern, m.measure φ γ := by
  rw [instanceWeight]

lemma instanceWeight_nonneg [DecidableEq ι] (m : NormUtility) (γ : StreamInstance ι) :
    0 ≤ instanceWeight m γ :=
  Finset.sum_nonneg fun _ _ ↦ m.measure_nonneg _ _

/-- Weight $\omega_m^\gamma(\ell) = \sum_{\varphi \preceq \gamma \wedge \|\varphi\| = \ell}
m(\varphi, \gamma)$ of norm-`ℓ` subpatterns of `γ` (`tex/contribution.tex:162`). -/
noncomputable def instanceWeightOfNorm [DecidableEq ι]
    (m : NormUtility) (γ : StreamInstance ι) (ℓ : ℕ) : ℝ :=
  ∑ φ ∈ subpatternsOfNorm γ.toPattern ℓ, m.measure φ γ

lemma instanceWeightOfNorm_def [DecidableEq ι]
    (m : NormUtility) (γ : StreamInstance ι) (ℓ : ℕ) :
    instanceWeightOfNorm m γ ℓ = ∑ φ ∈ subpatternsOfNorm γ.toPattern ℓ, m.measure φ γ := by
  rw [instanceWeightOfNorm]

lemma instanceWeightOfNorm_nonneg [DecidableEq ι]
    (m : NormUtility) (γ : StreamInstance ι) (ℓ : ℕ) :
    0 ≤ instanceWeightOfNorm m γ ℓ :=
  Finset.sum_nonneg fun _ _ ↦ m.measure_nonneg _ _

theorem instanceWeight_eq_sum_norm [DecidableEq ι]
    (m : NormUtility) (γ : StreamInstance ι) :
    instanceWeight m γ = ∑ ℓ ∈ Finset.Icc 1 γ.toPattern.norm, instanceWeightOfNorm m γ ℓ := by
  rw [instanceWeight_def]
  have hmaps : ∀ φ ∈ subpatterns γ.toPattern, φ.norm ∈ Finset.Icc 1 γ.toPattern.norm := by
    intro φ hφ
    rw [mem_subpatterns_iff] at hφ
    exact Finset.mem_Icc.2 ⟨φ.norm_pos, Pattern.norm_le_of_le hφ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun φ ↦ m.measure φ γ)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [instanceWeightOfNorm_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext φ
  simp

/-- Utility measure $m(\varphi, \mathbf{B}) = \sum_{\gamma \in \mathbf{B}} m(\varphi, \gamma)$
of pattern `φ` inside batch `B` (`tex/analysis.tex:27`). -/
noncomputable def batchMeasure [DecidableEq ι]
    (m : NormUtility) (φ : Pattern ι) (B : Batch ι) : ℝ :=
  ∑ j : Fin B.length, m.measure φ B[j]

lemma batchMeasure_def [DecidableEq ι] (m : NormUtility) (φ : Pattern ι) (B : Batch ι) :
    batchMeasure m φ B = ∑ j : Fin B.length, m.measure φ B[j] := by rw [batchMeasure]

lemma batchMeasure_nonneg [DecidableEq ι] (m : NormUtility) (φ : Pattern ι) (B : Batch ι) :
    0 ≤ batchMeasure m φ B :=
  Finset.sum_nonneg fun _ _ ↦ m.measure_nonneg _ _

lemma batchMeasure_eq_zero_of_notMem [DecidableEq ι]
    (m : NormUtility) {φ : Pattern ι} {B : Batch ι} (h : φ ∉ B.patterns) :
    batchMeasure m φ B = 0 := by
  rw [batchMeasure_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : ¬ φ ≤ B[j].toPattern := fun hj ↦ h (Batch.mem_patterns_iff.2 ⟨j, hj⟩)
  exact m.measure_eq_zero_of_not_le hnot

/-- Total weight $\omega_m(\mathbf{B}) = \sum_{\gamma \in \mathbf{B}} \omega_m(\gamma)$
of batch `B` (`tex/contribution.tex:23`). -/
noncomputable def batchWeight [DecidableEq ι] (m : NormUtility) (B : Batch ι) : ℝ :=
  ∑ j : Fin B.length, instanceWeight m B[j]

lemma batchWeight_def [DecidableEq ι] (m : NormUtility) (B : Batch ι) :
    batchWeight m B = ∑ j : Fin B.length, instanceWeight m B[j] := by rw [batchWeight]

lemma batchWeight_nonneg [DecidableEq ι] (m : NormUtility) (B : Batch ι) :
    0 ≤ batchWeight m B :=
  Finset.sum_nonneg fun _ _ ↦ instanceWeight_nonneg m _

theorem batchWeight_eq_sum_finset [DecidableEq ι]
    (m : NormUtility) (B : Batch ι) {L : Finset (Pattern ι)} (hBL : B.patterns ⊆ L) :
    batchWeight m B = ∑ φ ∈ L, batchMeasure m φ B := by
  rw [batchWeight_def]
  calc
    ∑ j : Fin B.length, instanceWeight m B[j]
      = ∑ j : Fin B.length, ∑ φ ∈ L, m.measure φ B[j] := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [instanceWeight_def]
        refine Finset.sum_subset (fun φ hφ ↦ hBL (Batch.mem_patterns_iff.2
          ⟨j, mem_subpatterns_iff.1 hφ⟩)) ?_
        intro φ _ hnot
        rw [mem_subpatterns_iff] at hnot
        exact m.measure_eq_zero_of_not_le hnot
    _ = ∑ φ ∈ L, ∑ j : Fin B.length, m.measure φ B[j] := Finset.sum_comm
    _ = ∑ φ ∈ L, batchMeasure m φ B := by simp only [batchMeasure_def]

theorem batchWeight_eq_sum_patterns [DecidableEq ι] (m : NormUtility) (B : Batch ι) :
    batchWeight m B = ∑ φ ∈ B.patterns, batchMeasure m φ B :=
  batchWeight_eq_sum_finset m B Finset.Subset.rfl

/-- Temporal damping function $\nabla_\varepsilon(t_n, t_j) = e^{-(t_n - t_j)\varepsilon}$
(`tex/problem.tex:59-61`). -/
noncomputable def damping (ε tNow tPrev : ℝ) : ℝ :=
  Real.exp (-(tNow - tPrev) * ε)

lemma damping_def (ε tNow tPrev : ℝ) :
    damping ε tNow tPrev = Real.exp (-(tNow - tPrev) * ε) := by rw [damping]

@[simp]
lemma damping_zero_factor (tNow tPrev : ℝ) : damping 0 tNow tPrev = 1 := by
  simp [damping_def]

@[simp]
lemma damping_self (ε t : ℝ) : damping ε t t = 1 := by
  simp [damping_def]

lemma damping_pos (ε tNow tPrev : ℝ) : 0 < damping ε tNow tPrev :=
  Real.exp_pos _

lemma damping_nonneg (ε tNow tPrev : ℝ) : 0 ≤ damping ε tNow tPrev :=
  (damping_pos ε tNow tPrev).le

lemma damping_mul_exp (ε tNow tPrev : ℝ) :
    damping ε tNow tPrev = Real.exp (tPrev * ε) / Real.exp (tNow * ε) := by
  rw [damping_def, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- Global pattern utility $G_m(\varphi, \mathcal{D})$ without temporal bias
(`def:patGlobUtil`, `tex/problem.tex:49-55`). -/
noncomputable def globalUtility [DecidableEq ι]
    (m : NormUtility) (φ : Pattern ι) (D : DataStream ι) : ℝ :=
  ∑ i : Fin D.batches.length, batchMeasure m φ D.batches[i].batch

lemma globalUtility_def [DecidableEq ι] (m : NormUtility) (φ : Pattern ι) (D : DataStream ι) :
    globalUtility m φ D = ∑ i : Fin D.batches.length, batchMeasure m φ D.batches[i].batch := by
  rw [globalUtility]

theorem globalUtility_freq_eq_frequency [DecidableEq ι]
    (φ : Pattern ι) (D : DataStream ι)
    (hunw : ∀ (i : Fin D.batches.length) (j : Fin D.batches[i].batch.length),
      ∃ γ : Pattern ι, D.batches[i].batch[j] = .unweighted γ) :
    globalUtility NormUtility.freq φ D = (frequency φ D : ℝ) := by
  rw [globalUtility_def, frequency, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [batchMeasure_def, batchFreq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨γ, hγ⟩ := hunw i j
  rw [hγ]
  by_cases hle : φ ≤ γ
  · have hle' : φ ≤ (StreamInstance.unweighted γ).toPattern := by simpa using hle
    simp only [hle', ↓reduceIte, NormUtility.measure_freq_unweighted hle]
  · have hnot' : ¬ φ ≤ (StreamInstance.unweighted γ).toPattern := by simpa using hle
    simp only [hnot', ↓reduceIte, NormUtility.measure_eq_zero_of_not_le _ hnot']

theorem globalUtility_area_eq [DecidableEq ι]
    (φ : Pattern ι) (D : DataStream ι)
    (hunw : ∀ (i : Fin D.batches.length) (j : Fin D.batches[i].batch.length),
      ∃ γ : Pattern ι, D.batches[i].batch[j] = .unweighted γ) :
    globalUtility NormUtility.area φ D = (frequency φ D : ℝ) * (φ.norm : ℝ) := by
  rw [globalUtility_def, frequency, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [batchMeasure_def, batchFreq_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨γ, hγ⟩ := hunw i j
  rw [hγ]
  by_cases hle : φ ≤ γ
  · have hle' : φ ≤ (StreamInstance.unweighted γ).toPattern := by simpa using hle
    simp only [hle', ↓reduceIte, one_mul, NormUtility.measure_area_unweighted hle]
  · have hnot' : ¬ φ ≤ (StreamInstance.unweighted γ).toPattern := by simpa using hle
    simp only [hnot', ↓reduceIte, zero_mul, NormUtility.measure_eq_zero_of_not_le _ hnot']

theorem globalUtility_decay_eq [DecidableEq ι]
    (α : ℝ) (hα : 0 ≤ α) (φ : Pattern ι) (D : DataStream ι)
    (hunw : ∀ (i : Fin D.batches.length) (j : Fin D.batches[i].batch.length),
      ∃ γ : Pattern ι, D.batches[i].batch[j] = .unweighted γ) :
    globalUtility (NormUtility.decay α hα) φ D = (frequency φ D : ℝ) * α ^ φ.norm := by
  rw [globalUtility_def, frequency, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [batchMeasure_def, batchFreq_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨γ, hγ⟩ := hunw i j
  rw [hγ]
  by_cases hle : φ ≤ γ
  · have hle' : φ ≤ (StreamInstance.unweighted γ).toPattern := by simpa using hle
    simp only [hle', ↓reduceIte, one_mul, NormUtility.measure_decay_unweighted α hα hle]
  · have hnot' : ¬ φ ≤ (StreamInstance.unweighted γ).toPattern := by simpa using hle
    simp only [hnot', ↓reduceIte, zero_mul, NormUtility.measure_eq_zero_of_not_le _ hnot']

/-- Damped global pattern utility evaluated against reference timestamp `tNow`. -/
noncomputable def globalUtilityDampedAt [DecidableEq ι]
    (m : NormUtility) (ε tNow : ℝ) (φ : Pattern ι) (batches : List (TimedBatch ι)) : ℝ :=
  ∑ i : Fin batches.length, batchMeasure m φ batches[i].batch * damping ε tNow batches[i].time

lemma globalUtilityDampedAt_def [DecidableEq ι]
    (m : NormUtility) (ε tNow : ℝ) (φ : Pattern ι) (batches : List (TimedBatch ι)) :
    globalUtilityDampedAt m ε tNow φ batches =
      ∑ i : Fin batches.length,
        batchMeasure m φ batches[i].batch * damping ε tNow batches[i].time := by
  rw [globalUtilityDampedAt]

/-- Pattern global utility under temporal bias $G_m^\varepsilon(\varphi, \mathcal{D})$
(`def:patGlobUtilunderTemporalBias`, `tex/problem.tex:71-77`). -/
noncomputable def globalUtilityDamped [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (φ : Pattern ι) (D : DataStream ι) : ℝ :=
  match D.batches.getLast? with
  | none => 0
  | some tb => globalUtilityDampedAt m ε tb.time φ D.batches

@[simp]
lemma globalUtilityDamped_eq_of_ne_nil [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (φ : Pattern ι) (D : DataStream ι) (hne : D.batches ≠ []) :
    globalUtilityDamped m ε φ D =
      globalUtilityDampedAt m ε (D.lastTime hne) φ D.batches := by
  simp [globalUtilityDamped, List.getLast?_eq_some_getLast hne, DataStream.lastTime]

@[simp]
lemma globalUtilityDamped_nil [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (φ : Pattern ι) {D : DataStream ι} (h : D.batches = []) :
    globalUtilityDamped m ε φ D = 0 := by
  simp [globalUtilityDamped, h]

lemma globalUtilityDamped_nonneg [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (φ : Pattern ι) (D : DataStream ι) :
    0 ≤ globalUtilityDamped m ε φ D := by
  by_cases hne : D.batches = []
  · simp [globalUtilityDamped, hne]
  · rw [globalUtilityDamped_eq_of_ne_nil _ _ _ _ hne, globalUtilityDampedAt_def]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (batchMeasure_nonneg m φ _) (damping_nonneg ε (D.lastTime hne) _)

theorem globalUtilityDamped_zero_eq_globalUtility [DecidableEq ι]
    (m : NormUtility) (φ : Pattern ι) (D : DataStream ι) :
    globalUtilityDamped m 0 φ D = globalUtility m φ D := by
  by_cases hne : D.batches = []
  · simp [globalUtilityDamped, globalUtility_def, hne]
  · rw [globalUtilityDamped_eq_of_ne_nil _ _ _ _ hne, globalUtilityDampedAt_def, globalUtility_def]
    simp

lemma globalUtilityDamped_eq_zero_of_notMem_language [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) {φ : Pattern ι} {D : DataStream ι} (h : φ ∉ D.language) :
    globalUtilityDamped m ε φ D = 0 := by
  by_cases hne : D.batches = []
  · simp [globalUtilityDamped, hne]
  · rw [globalUtilityDamped_eq_of_ne_nil _ _ _ _ hne, globalUtilityDampedAt_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : φ ∉ D.batches[i].batch.patterns := fun hi ↦ by
      apply h
      rw [DataStream.mem_language_iff]
      obtain ⟨j, hj⟩ := Batch.mem_patterns_iff.1 hi
      exact ⟨i, j, hj⟩
    rw [batchMeasure_eq_zero_of_notMem m hnot, zero_mul]

/-- Total damped weight $\sum_{i=1}^n \omega_m(\mathbf{B}_i) \nabla_\varepsilon(t_n, t_i)$
of a data stream `D`. -/
noncomputable def totalDampedWeight [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (D : DataStream ι) : ℝ :=
  match D.batches.getLast? with
  | none => 0
  | some tb =>
    ∑ i : Fin D.batches.length,
      batchWeight m D.batches[i].batch * damping ε tb.time D.batches[i].time

@[simp]
lemma totalDampedWeight_eq_of_ne_nil [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (D : DataStream ι) (hne : D.batches ≠ []) :
    totalDampedWeight m ε D =
      ∑ i : Fin D.batches.length,
        batchWeight m D.batches[i].batch * damping ε (D.lastTime hne) D.batches[i].time := by
  simp [totalDampedWeight, List.getLast?_eq_some_getLast hne, DataStream.lastTime]

@[simp]
lemma totalDampedWeight_nil [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) {D : DataStream ι} (h : D.batches = []) :
    totalDampedWeight m ε D = 0 := by
  simp [totalDampedWeight, h]

lemma totalDampedWeight_nonneg [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (D : DataStream ι) :
    0 ≤ totalDampedWeight m ε D := by
  by_cases h : D.batches = []
  · rw [totalDampedWeight_nil m ε h]
  · rw [totalDampedWeight_eq_of_ne_nil _ _ _ h]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (batchWeight_nonneg m _) (damping_nonneg ε (D.lastTime h) _)

/-- Key normalization equivalence (`tex/analysis.tex:49`): summing
$G_m^\varepsilon(\varphi, \mathcal{D})$ over $\mathcal{L}(\mathcal{D})$ equals the total damped
batch weight of $\mathcal{D}$. -/
theorem sum_language_globalUtilityDamped [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (D : DataStream ι) :
    ∑ φ ∈ D.language, globalUtilityDamped m ε φ D = totalDampedWeight m ε D := by
  by_cases hne : D.batches = []
  · simp [globalUtilityDamped, totalDampedWeight, hne]
  · rw [totalDampedWeight_eq_of_ne_nil _ _ _ hne]
    calc
      ∑ φ ∈ D.language, globalUtilityDamped m ε φ D
        = ∑ φ ∈ D.language,
            ∑ i : Fin D.batches.length,
              batchMeasure m φ D.batches[i].batch *
                damping ε (D.lastTime hne) D.batches[i].time := by
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          rw [globalUtilityDamped_eq_of_ne_nil _ _ _ _ hne, globalUtilityDampedAt_def]
      _ = ∑ i : Fin D.batches.length,
            ∑ φ ∈ D.language,
              batchMeasure m φ D.batches[i].batch *
                damping ε (D.lastTime hne) D.batches[i].time :=
          Finset.sum_comm
      _ = ∑ i : Fin D.batches.length,
            (∑ φ ∈ D.language, batchMeasure m φ D.batches[i].batch) *
              damping ε (D.lastTime hne) D.batches[i].time := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ i : Fin D.batches.length,
            batchWeight m D.batches[i].batch * damping ε (D.lastTime hne) D.batches[i].time := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          refine (batchWeight_eq_sum_finset m D.batches[i].batch fun φ hφ ↦ ?_).symm
          rw [DataStream.mem_language_iff]
          obtain ⟨j, hj⟩ := Batch.mem_patterns_iff.1 hφ
          exact ⟨i, j, hj⟩

/-- Target sampling distribution (`Problem Definition`, `tex/problem.tex:156-160`):
$\mathbb{P}(\varphi_j, \mathcal{D}) = G_m^\varepsilon(\varphi_j, \mathcal{D}) /
\sum_{\varphi \in \mathcal{L}(\mathcal{D})} G_m^\varepsilon(\varphi, \mathcal{D})$. -/
noncomputable def targetPatternProb [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (D : DataStream ι) (φ : Pattern ι) : ℝ :=
  globalUtilityDamped m ε φ D / ∑ ψ ∈ D.language, globalUtilityDamped m ε ψ D

lemma targetPatternProb_def [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (D : DataStream ι) (φ : Pattern ι) :
    targetPatternProb m ε D φ =
      globalUtilityDamped m ε φ D / ∑ ψ ∈ D.language, globalUtilityDamped m ε ψ D := by
  rw [targetPatternProb]

lemma targetPatternProb_nonneg [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (D : DataStream ι) (φ : Pattern ι) :
    0 ≤ targetPatternProb m ε D φ :=
  div_nonneg (globalUtilityDamped_nonneg m ε φ D)
    (Finset.sum_nonneg fun _ _ ↦ globalUtilityDamped_nonneg m ε _ D)

theorem sum_language_targetPatternProb_eq_one [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (D : DataStream ι)
    (hpos : 0 < ∑ ψ ∈ D.language, globalUtilityDamped m ε ψ D) :
    ∑ φ ∈ D.language, targetPatternProb m ε D φ = 1 := by
  simp only [targetPatternProb, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hpos.ne'

end StreamsAndGlobalUtility

section ExampleOne

/-- Example 1, Table `tab:toy_seq` (`tex/problem.tex:86-98`): evaluates $U$, $G_{\mathrm{freq}}$,
$G_{\mathrm{area}}^0$, and $G_{\mathrm{area}}^{0.1}$ on the two-batch sequential stream, while
showing the row label `$G_{freq}^{0.1}$` in `tex/problem.tex:96` differs from `$G_{area}^{0.1}$`. -/
theorem example_toy_seq :
    let A : Itemset (Fin 3) := ⟨{0}, by simp⟩
    let B : Itemset (Fin 3) := ⟨{1}, by simp⟩
    let C : Itemset (Fin 3) := ⟨{2}, by simp⟩
    let AC : Itemset (Fin 3) := ⟨{0, 2}, by simp⟩
    let ABC : Itemset (Fin 3) := ⟨{0, 1, 2}, by simp⟩
    let φ : Pattern (Fin 3) := ⟨[A, C], by simp⟩
    let γ₁ : Pattern (Fin 3) := ⟨[A, B, AC, B], by simp⟩
    let γ₂ : Pattern (Fin 3) := ⟨[ABC, C, AC], by simp⟩
    let γ₃ : Pattern (Fin 3) := ⟨[B, AC, A], by simp⟩
    let D : DataStream (Fin 3) :=
      { batches :=
          [ ⟨1, [.unweighted γ₁, .unweighted γ₂]⟩,
            ⟨2, [.unweighted γ₃]⟩ ]
        strictMono_time := by
          intro a b hab
          have ha : a.1 < 2 := a.isLt
          have hb : b.1 < 2 := b.isLt
          have h0 : a.1 = 0 := by change a.1 < b.1 at hab; omega
          have h1 : b.1 = 1 := by change a.1 < b.1 at hab; omega
          simp [h0, h1] }
    (StreamInstance.unweighted γ₁).unitUtility φ = 1 ∧
    (StreamInstance.unweighted γ₂).unitUtility φ = 1 ∧
    (StreamInstance.unweighted γ₃).unitUtility φ = 0 ∧
    globalUtility NormUtility.freq φ D = 2 ∧
    globalUtilityDamped NormUtility.area 0 φ D = 4 ∧
    globalUtilityDamped NormUtility.area (1 / 10 : ℝ) φ D = 4 * Real.exp (-(1 / 10 : ℝ)) ∧
    globalUtilityDamped NormUtility.freq (1 / 10 : ℝ) φ D = 2 * Real.exp (-(1 / 10 : ℝ)) ∧
    globalUtilityDamped NormUtility.freq (1 / 10 : ℝ) φ D ≠ 4 * Real.exp (-(1 / 10 : ℝ)) := by
  intro A B C AC ABC φ γ₁ γ₂ γ₃ D
  have h1 : φ ≤ γ₁ := by
    rw [Pattern.le_def]
    refine .cons le_rfl (.skip B (.cons ?_ (.nil [B])))
    rw [Itemset.le_iff]
    simp [C, AC]
  have h2 : φ ≤ γ₂ := by
    rw [Pattern.le_def]
    refine .cons ?_ (.cons le_rfl (.nil [AC]))
    rw [Itemset.le_iff]
    simp [A, ABC]
  have h3 : ¬ φ ≤ γ₃ := by
    intro hle
    rw [Pattern.le_def] at hle
    cases hle with
    | cons hAB _ =>
      have h0 : (0 : Fin 3) ∈ B.support := hAB (by simp [A])
      simp [B] at h0
    | skip _ h1' =>
      cases h1' with
      | cons _ h2' =>
        cases h2' with
        | cons hCA _ =>
          have h2mem : (2 : Fin 3) ∈ A.support := hCA (by simp [C])
          simp [A] at h2mem
        | skip _ h3' => exact not_patternLeList_cons_nil C [] h3'
      | skip _ h2' =>
        have hlen := patternLeList_length_le h2'
        simp [φ] at hlen
  have hnorm : (φ.norm : ℝ) = 2 := by
    simp [φ, Pattern.norm_def, Itemset.card_def, A, C]
  have hu1 : (StreamInstance.unweighted γ₁).unitUtility φ = 1 :=
    StreamInstance.unitUtility_unweighted_of_le h1
  have hu2 : (StreamInstance.unweighted γ₂).unitUtility φ = 1 :=
    StreamInstance.unitUtility_unweighted_of_le h2
  have hu3 : (StreamInstance.unweighted γ₃).unitUtility φ = 0 :=
    StreamInstance.unitUtility_eq_zero_of_not_le (by simpa using h3)
  have hDne : D.batches ≠ [] := by simp [D]
  have hlast : D.lastTime hDne = 2 := by simp [DataStream.lastTime, D]
  have hGfreq0 : globalUtility NormUtility.freq φ D = 2 := by
    rw [globalUtility_def]
    simp only [D, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    simp only [batchMeasure_def, NormUtility.measure_def, NormUtility.apply_def,
      NormUtility.freq_eval, Nat.reduceAdd, Fin.isValue, Fin.getElem_fin,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, Nat.mod_succ,
      List.getElem_cons_succ, List.length_cons, List.length_nil, Fin.sum_univ_two,
      Fin.sum_univ_one]
    rw [hu1, hu2, hu3]
    norm_num
  have hGarea0 : globalUtilityDamped NormUtility.area 0 φ D = 4 := by
    rw [globalUtilityDamped_zero_eq_globalUtility, globalUtility_def]
    simp only [D, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    simp only [batchMeasure_def, NormUtility.measure_def, NormUtility.apply_def,
      NormUtility.area_eval, Nat.reduceAdd, Fin.isValue, Fin.getElem_fin,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, Nat.mod_succ,
      List.getElem_cons_succ, List.length_cons, List.length_nil, Fin.sum_univ_two,
      Fin.sum_univ_one, hnorm]
    rw [hu1, hu2, hu3]
    norm_num
  have hGarea_d :
      globalUtilityDamped NormUtility.area (1 / 10 : ℝ) φ D = 4 * Real.exp (-(1 / 10 : ℝ)) := by
    rw [globalUtilityDamped_eq_of_ne_nil _ _ _ _ hDne, hlast, globalUtilityDampedAt_def]
    simp only [D, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    simp only [batchMeasure_def, NormUtility.measure_def, NormUtility.apply_def,
      NormUtility.area_eval, Nat.reduceAdd, Fin.isValue, Fin.getElem_fin,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, one_div, Nat.mod_succ,
      List.getElem_cons_succ, List.length_cons, List.length_nil, Fin.sum_univ_two,
      Fin.sum_univ_one, hnorm, damping_def]
    rw [hu1, hu2, hu3]
    norm_num
  have hGfreq_d :
      globalUtilityDamped NormUtility.freq (1 / 10 : ℝ) φ D = 2 * Real.exp (-(1 / 10 : ℝ)) := by
    rw [globalUtilityDamped_eq_of_ne_nil _ _ _ _ hDne, hlast, globalUtilityDampedAt_def]
    simp only [D, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    simp only [batchMeasure_def, NormUtility.measure_def, NormUtility.apply_def,
      NormUtility.freq_eval, Nat.reduceAdd, Fin.isValue, Fin.getElem_fin,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, one_div, Nat.mod_succ,
      List.getElem_cons_succ, List.length_cons, List.length_nil, Fin.sum_univ_two,
      Fin.sum_univ_one, damping_def, mul_one]
    rw [hu1, hu2, hu3]
    norm_num
  refine ⟨hu1, hu2, hu3, hGfreq0, hGarea0, hGarea_d, hGfreq_d, ?_⟩
  rw [hGfreq_d]
  have hexp : Real.exp (-(1 / 10 : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  intro heq
  apply hexp
  linarith

/-- Example 1, Table `tab:toy_wItemset` (`tex/problem.tex:106-118`): evaluates $U$,
$G_{\mathrm{hui}}$, $G_{\mathrm{haui}}^0$, and $G_{\mathrm{hui}}^{0.1}$ on the two-batch weighted
itemset stream. -/
theorem example_toy_wItemset :
    let BC : Itemset (Fin 5) := ⟨{1, 2}, by simp⟩
    let ABC : Itemset (Fin 5) := ⟨{0, 1, 2}, by simp⟩
    let AC : Itemset (Fin 5) := ⟨{0, 2}, by simp⟩
    let BCDE : Itemset (Fin 5) := ⟨{1, 2, 3, 4}, by simp⟩
    let φ : Pattern (Fin 5) := Pattern.singleton BC
    let w₁ : Fin 5 → ℝ := fun e ↦ if e = 1 then (3 / 2 : ℝ) else 2
    let w₂ : Fin 5 → ℝ := fun _ ↦ (3 : ℝ)
    let w₃ : Fin 5 → ℝ := fun e ↦ if e = 1 ∨ e = 3 then (2 : ℝ) else 1
    let γ₁ : WeightedItemset (Fin 5) :=
      ⟨ABC, w₁, fun e _ ↦ by dsimp [w₁]; split_ifs <;> norm_num⟩
    let γ₂ : WeightedItemset (Fin 5) := ⟨AC, w₂, fun _ _ ↦ by norm_num⟩
    let γ₃ : WeightedItemset (Fin 5) :=
      ⟨BCDE, w₃, fun e _ ↦ by dsimp [w₃]; split_ifs <;> norm_num⟩
    let D : DataStream (Fin 5) :=
      { batches :=
          [ ⟨1, [.weighted γ₁]⟩,
            ⟨2, [.weighted γ₂, .weighted γ₃]⟩ ]
        strictMono_time := by
          intro a b hab
          have ha : a.1 < 2 := a.isLt
          have hb : b.1 < 2 := b.isLt
          have h0 : a.1 = 0 := by change a.1 < b.1 at hab; omega
          have h1 : b.1 = 1 := by change a.1 < b.1 at hab; omega
          simp [h0, h1] }
    (StreamInstance.weighted γ₁).unitUtility φ = (7 / 2 : ℝ) ∧
    (StreamInstance.weighted γ₂).unitUtility φ = 0 ∧
    (StreamInstance.weighted γ₃).unitUtility φ = 3 ∧
    globalUtility NormUtility.freq φ D = (13 / 2 : ℝ) ∧
    globalUtilityDamped NormUtility.invArea 0 φ D = (13 / 4 : ℝ) ∧
    globalUtilityDamped NormUtility.freq (1 / 10 : ℝ) φ D =
      (7 / 2 : ℝ) * Real.exp (-(1 / 10 : ℝ)) + 3 := by
  intro BC ABC AC BCDE φ w₁ w₂ w₃ γ₁ γ₂ γ₃ D
  have h1 : BC ≤ ABC := by
    rw [Itemset.le_iff]
    intro x hx
    simp only [BC, ABC, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have h2 : ¬ φ ≤ (StreamInstance.weighted γ₂).toPattern := by
    rw [StreamInstance.toPattern_weighted]
    intro hle
    obtain ⟨Y, hφ, hY⟩ := pattern_le_singleton_iff.1 hle
    have hYeq : Y = BC := by
      have : [Y] = [BC] := hφ.symm.trans (Pattern.toList_singleton BC)
      exact List.cons.inj this |>.1
    rw [hYeq, Itemset.le_iff] at hY
    have hmem : (1 : Fin 5) ∈ AC.support := hY (by simp [BC])
    simp [AC] at hmem
  have h3 : BC ≤ BCDE := by
    rw [Itemset.le_iff]
    intro x hx
    simp only [BC, BCDE, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hu1 : (StreamInstance.weighted γ₁).unitUtility φ = (7 / 2 : ℝ) := by
    dsimp [φ]
    rw [StreamInstance.unitUtility_weighted_singleton h1]
    have hne : (1 : Fin 5) ≠ 2 := by decide
    simp only [BC, Finset.sum_pair hne, w₁, γ₁]
    norm_num
  have hu2 : (StreamInstance.weighted γ₂).unitUtility φ = 0 :=
    StreamInstance.unitUtility_eq_zero_of_not_le h2
  have hu3 : (StreamInstance.weighted γ₃).unitUtility φ = 3 := by
    dsimp [φ]
    rw [StreamInstance.unitUtility_weighted_singleton h3]
    have hne : (1 : Fin 5) ≠ 2 := by decide
    simp only [BC, Finset.sum_pair hne, w₃, γ₃]
    norm_num
  have hnorm : (φ.norm : ℝ) = 2 := by
    have hne : (1 : Fin 5) ≠ 2 := by decide
    simp [φ, Pattern.norm_singleton, Itemset.card_def, BC, Finset.card_pair hne]
  have hDne : D.batches ≠ [] := by simp [D]
  have hlast : D.lastTime hDne = 2 := by simp [DataStream.lastTime, D]
  have hGhui : globalUtility NormUtility.freq φ D = (13 / 2 : ℝ) := by
    rw [globalUtility_def]
    simp only [D, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    simp only [batchMeasure_def, NormUtility.measure_def, NormUtility.apply_def,
      NormUtility.freq_eval, Nat.reduceAdd, Fin.isValue, Fin.getElem_fin,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, Nat.mod_succ,
      List.getElem_cons_succ, List.length_cons, List.length_nil, Fin.sum_univ_one,
      Fin.sum_univ_two]
    rw [hu1, hu2, hu3]
    norm_num
  have hGhaui : globalUtilityDamped NormUtility.invArea 0 φ D = (13 / 4 : ℝ) := by
    rw [globalUtilityDamped_zero_eq_globalUtility, globalUtility_def]
    simp only [D, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    simp only [batchMeasure_def, NormUtility.measure_def, NormUtility.apply_def,
      NormUtility.invArea_eval, Nat.reduceAdd, Fin.isValue, Fin.getElem_fin,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, Nat.mod_succ,
      List.getElem_cons_succ, List.length_cons, List.length_nil, Fin.sum_univ_one,
      Fin.sum_univ_two, hnorm]
    rw [hu1, hu2, hu3]
    norm_num
  have hGdamped :
      globalUtilityDamped NormUtility.freq (1 / 10 : ℝ) φ D =
        (7 / 2 : ℝ) * Real.exp (-(1 / 10 : ℝ)) + 3 := by
    rw [globalUtilityDamped_eq_of_ne_nil _ _ _ _ hDne, hlast, globalUtilityDampedAt_def]
    simp only [D, List.length_cons, List.length_nil]
    rw [Fin.sum_univ_two]
    simp only [batchMeasure_def, NormUtility.measure_def, NormUtility.apply_def,
      NormUtility.freq_eval, Nat.reduceAdd, Fin.isValue, Fin.getElem_fin,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.getElem_cons_zero, one_div, Nat.mod_succ,
      List.getElem_cons_succ, List.length_cons, List.length_nil, Fin.sum_univ_one,
      Fin.sum_univ_two, damping_def, mul_one]
    rw [hu1, hu2, hu3]
    norm_num
  exact ⟨hu1, hu2, hu3, hGhui, hGhaui, hGdamped⟩

end ExampleOne

end Papers.arxiv_2411_00074
