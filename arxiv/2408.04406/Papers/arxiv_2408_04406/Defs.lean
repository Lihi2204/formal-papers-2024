module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, Maria
   Prandini, "Finite sample learning of moving targets", arXiv:2408.04406,
   https://arxiv.org/abs/2408.04406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Order.SymmDiff

/-!
# Foundations for Finite-Sample Learning of Moving Targets

Core definitions and structural properties for learning a time-varying binary labeling mechanism
from finite i.i.d. samples (`arXiv:2408.04406`, Sections 2–3):

- **Probabilistic and empirical disagreement** (`probDisagreement`, `empDisagreement`,
  `sampleDisagreement`): probability of disagreement $\mathrm{er}(f, h) = \mathbb{P}\{x \in X :
  h(x) \ne f(x)\}$ between two binary concepts $f, h \subseteq X$, empirical disagreement
  $\widehat{\mathrm{er}}_m(f, h) = \frac{1}{m}\sum_{i=1}^m |f(x_i) - h(x_i)|$ with respect to a
  fixed concept $f$, and time-varying sample disagreement
  $\frac{1}{m}\sum_{i=1}^m |f_i(x_i) - h(x_i)|$ along a target sequence $f_1, \dots, f_m$.
- **Structured target drift** (`avgTargetDrift`, `TargetDriftBounds`): average disagreement
  $\mu = \frac{1}{m}\sum_{i=1}^m \mathrm{er}(f_i, f_{m+1})$ bounded between $\underline{\mu}$ and
  $\overline{\mu}$.
- **Minimal disagreement hypothesis set** (`minDisagreementSet`, `nonempty_minDisagreementSet`):
  set $M_m = \arg\min_{h \in \mathcal{H}} \frac{1}{m}\sum_{i=1}^m |f_i(x_i) - h(x_i)|$ and proof of
  nonemptiness via Sauer–Shelah–Perles trace cardinality bounds when $\mathcal{H}$ has finite VC
  dimension.
- **Binary function bridges** (`supportSet`, `indicatorOfSupport`): equivalence between
  $\{0, 1\}$-valued labeling functions $f : X \to \mathbb{R}$ and concept subsets
  $B \subseteq X$.

## Main declarations

- `Papers.arxiv_2408_04406.probDisagreement`, `Papers.arxiv_2408_04406.empDisagreement`,
  `Papers.arxiv_2408_04406.sampleDisagreement`
- `Papers.arxiv_2408_04406.avgTargetDrift`, `Papers.arxiv_2408_04406.TargetDriftBounds`
- `Papers.arxiv_2408_04406.minDisagreementSet`,
  `Papers.arxiv_2408_04406.nonempty_minDisagreementSet`,
  `Papers.arxiv_2408_04406.nonempty_minDisagreementSet_of_hasVCDimLe`
- `Papers.arxiv_2408_04406.supportSet`, `Papers.arxiv_2408_04406.indicatorOfSupport`

## Source correspondence

Corresponds to `2-LearningMovingTargets.tex` and
`3-FiniteSampleProbabilisticCertificates.tex` (`arXiv:2408.04406`):
- `\label{sec:2:LearningMovingTargets}`: `probDisagreement`,
  `empDisagreement`.
- `\label{assum:H}`: `ProbabilityTheory.HasVCDimLe`
  (`PaperLib.Probability.EmpiricalProcess.Shattering`).
- `\label{assum:mu}`: `avgTargetDrift`, `TargetDriftBounds`.
- `\label{def:mindis}`: `sampleDisagreement`, `minDisagreementSet`,
  `nonempty_minDisagreementSet`, `nonempty_minDisagreementSet_of_hasVCDimLe`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory symmDiff

namespace Papers.arxiv_2408_04406

/-! ### 1. Binary Labeling Functions and Concept Support Bridges -/

section BinaryBridge

variable {X : Type*}

/-- The support set `{x : X | f x = 1}` of a `{0, 1}`-valued labeling function `f : X → ℝ`. -/
def supportSet (f : X → ℝ) : Set X := {x : X | f x = 1}

/-- Unfolding lemma for `supportSet`. -/
lemma supportSet_def (f : X → ℝ) : supportSet f = {x : X | f x = 1} := rfl

/-- Membership characterization for `supportSet`. -/
@[simp, grind =]
lemma mem_supportSet_iff {f : X → ℝ} {x : X} : x ∈ supportSet f ↔ f x = 1 := Iff.rfl

/-- Indicator labeling function `B.indicator (1 : X → ℝ)` associated with a concept `B : Set X`. -/
def indicatorOfSupport (B : Set X) : X → ℝ := B.indicator (1 : X → ℝ)

/-- Unfolding lemma for `indicatorOfSupport`. -/
lemma indicatorOfSupport_def (B : Set X) : indicatorOfSupport B = B.indicator (1 : X → ℝ) := rfl

/-- Evaluation of `indicatorOfSupport` inside `B`. -/
@[simp]
lemma indicatorOfSupport_of_mem {B : Set X} {x : X} (hx : x ∈ B) :
    indicatorOfSupport B x = 1 :=
  Set.indicator_of_mem hx 1

/-- Evaluation of `indicatorOfSupport` outside `B`. -/
@[simp]
lemma indicatorOfSupport_of_notMem {B : Set X} {x : X} (hx : x ∉ B) :
    indicatorOfSupport B x = 0 :=
  Set.indicator_of_notMem hx 1

/-- `indicatorOfSupport B` takes values in `{0, 1}`. -/
lemma indicatorOfSupport_zero_or_one (B : Set X) (x : X) :
    indicatorOfSupport B x = 0 ∨ indicatorOfSupport B x = 1 := by
  by_cases hx : x ∈ B
  · exact Or.inr (indicatorOfSupport_of_mem hx)
  · exact Or.inl (indicatorOfSupport_of_notMem hx)

/-- Recovering `B` as `supportSet (indicatorOfSupport B)`. -/
@[simp, grind =]
lemma supportSet_indicatorOfSupport (B : Set X) :
    supportSet (indicatorOfSupport B) = B := by
  ext x
  by_cases hx : x ∈ B <;> simp [hx]

/-- Recovering a `{0, 1}`-valued function `f` from `supportSet f`. -/
lemma indicatorOfSupport_supportSet {f : X → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) :
    indicatorOfSupport (supportSet f) = f := by
  ext x
  rcases hf x with h0 | h1
  · have hx : x ∉ supportSet f := by simp [h0]
    simp [hx, h0]
  · simp [h1]

/-- Pointwise absolute difference of two concept indicators equals the indicator of their
symmetric difference. -/
lemma abs_indicatorOfSupport_sub_eq (B₁ B₂ : Set X) (x : X) :
    |indicatorOfSupport B₁ x - indicatorOfSupport B₂ x| = indicatorOfSupport (B₁ ∆ B₂) x := by
  by_cases h1 : x ∈ B₁ <;> by_cases h2 : x ∈ B₂ <;> simp [h1, h2, mem_symmDiff]

end BinaryBridge

/-! ### 2. Probabilistic Disagreement, Empirical Disagreement, and Target Drift -/

section Disagreement

variable {X : Type*} [MeasurableSpace X]

/-- Probabilistic disagreement $\mathrm{er}(f, h) = \mathbb{P}\{x \in X : h(x) \ne f(x)\}$ between
two concepts $f, h \subseteq X$, represented as `P.real (f ∆ h)`. -/
def probDisagreement (P : Measure X) (f h : Set X) : ℝ :=
  P.real (f ∆ h)

/-- Definitional expansion of `probDisagreement`. -/
lemma probDisagreement_def (P : Measure X) (f h : Set X) :
    probDisagreement P f h = P.real (f ∆ h) := rfl

/-- `probDisagreement` is nonnegative. -/
theorem probDisagreement_nonneg (P : Measure X) (f h : Set X) :
    0 ≤ probDisagreement P f h :=
  measureReal_nonneg

/-- `probDisagreement` is at most `1` for any probability measure `P`. -/
theorem probDisagreement_le_one (P : Measure X) [IsProbabilityMeasure P] (f h : Set X) :
    probDisagreement P f h ≤ 1 :=
  measureReal_le_one

/-- `probDisagreement` of a concept with itself vanishes. -/
@[simp, grind =]
theorem probDisagreement_self (P : Measure X) (f : Set X) :
    probDisagreement P f f = 0 := by
  simp [probDisagreement_def]

/-- `probDisagreement` is symmetric. -/
theorem probDisagreement_symm (P : Measure X) (f h : Set X) :
    probDisagreement P f h = probDisagreement P h f := by
  rw [probDisagreement_def, probDisagreement_def, symmDiff_comm]

/-- `probDisagreement` equals the probability of the set where the indicator functions differ. -/
theorem probDisagreement_eq_measureReal_ne (P : Measure X) (f h : Set X) :
    probDisagreement P f h =
      P.real {x : X | indicatorOfSupport h x ≠ indicatorOfSupport f x} := by
  rw [probDisagreement_def]
  congr 1
  ext x
  by_cases hf : x ∈ f <;> by_cases hh : x ∈ h <;> simp [hf, hh, mem_symmDiff]

/-- `probDisagreement` equals the integral $\int | \mathbf{1}_f(x) - \mathbf{1}_h(x) | \, dP(x)$
for measurable concepts. -/
theorem probDisagreement_eq_integral_abs_sub (P : Measure X)
    {f h : Set X} (hf : MeasurableSet f) (hh : MeasurableSet h) :
    probDisagreement P f h =
      ∫ x, |indicatorOfSupport f x - indicatorOfSupport h x| ∂P := by
  simp_rw [abs_indicatorOfSupport_sub_eq, indicatorOfSupport_def]
  rw [integral_indicator_one (hf.symmDiff hh), probDisagreement_def]

/-- Triangle inequality for `probDisagreement`. -/
theorem probDisagreement_triangle (P : Measure X) [IsFiniteMeasure P] (f g h : Set X) :
    probDisagreement P f h ≤ probDisagreement P f g + probDisagreement P g h := by
  have hsub : f ∆ h ⊆ (f ∆ g) ∪ (g ∆ h) := symmDiff_triangle f g h
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end Disagreement

section EmpiricalDisagreement

variable {X : Type*} {m : ℕ}

/-- Empirical disagreement $\widehat{\mathrm{er}}_m(f, h) = \frac{1}{m} \sum_{i=1}^m
|\mathbf{1}_f(x_i) - \mathbf{1}_h(x_i)|$ between a fixed concept $f$ and hypothesis $h$ on an
$m$-tuple $x : \mathrm{Fin}\,m \to X$. -/
def empDisagreement (f h : Set X) (x : Fin m → X) : ℝ :=
  ((m : ℝ)⁻¹) * ∑ i : Fin m, |indicatorOfSupport f (x i) - indicatorOfSupport h (x i)|

/-- Definitional expansion of `empDisagreement`. -/
lemma empDisagreement_def (f h : Set X) (x : Fin m → X) :
    empDisagreement f h x =
      ((m : ℝ)⁻¹) * ∑ i : Fin m, |indicatorOfSupport f (x i) - indicatorOfSupport h (x i)| := rfl

/-- Bridge from `empDisagreement` to `ProbabilityTheory.empiricalExpectation`. -/
theorem empDisagreement_eq_empiricalExpectation (f h : Set X) (x : Fin m → X) :
    empDisagreement f h x =
      ProbabilityTheory.empiricalExpectation x (indicatorOfSupport (f ∆ h)) := by
  simp_rw [empDisagreement_def, abs_indicatorOfSupport_sub_eq,
    ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]

/-- `empDisagreement` is nonnegative. -/
theorem empDisagreement_nonneg (f h : Set X) (x : Fin m → X) :
    0 ≤ empDisagreement f h x := by
  rw [empDisagreement_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `empDisagreement` is at most `1`. -/
theorem empDisagreement_le_one (f h : Set X) (x : Fin m → X) :
    empDisagreement f h x ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [empDisagreement_def]
  · rw [empDisagreement_def]
    have hsum :
        ∑ i : Fin m, |indicatorOfSupport f (x i) - indicatorOfSupport h (x i)| ≤ (m : ℝ) := by
      have hterm : ∀ i : Fin m,
          |indicatorOfSupport f (x i) - indicatorOfSupport h (x i)| ≤ 1 := fun i ↦ by
        rw [abs_indicatorOfSupport_sub_eq]
        rcases indicatorOfSupport_zero_or_one (f ∆ h) (x i) with h0 | h1 <;> linarith
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    calc ((m : ℝ)⁻¹) * ∑ i : Fin m, |indicatorOfSupport f (x i) - indicatorOfSupport h (x i)|
        ≤ ((m : ℝ)⁻¹) * (m : ℝ) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'

/-- `empDisagreement` of a concept with itself vanishes. -/
@[simp, grind =]
theorem empDisagreement_self (f : Set X) (x : Fin m → X) :
    empDisagreement f f x = 0 := by
  simp [empDisagreement_def]

/-- `empDisagreement` is symmetric. -/
theorem empDisagreement_symm (f h : Set X) (x : Fin m → X) :
    empDisagreement f h x = empDisagreement h f x := by
  simp_rw [empDisagreement_def, abs_sub_comm]

/-- Triangle inequality for `empDisagreement`. -/
theorem empDisagreement_triangle (f g h : Set X) (x : Fin m → X) :
    empDisagreement f h x ≤ empDisagreement f g x + empDisagreement g h x := by
  simp_rw [empDisagreement_def, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg m))
  exact abs_sub_le _ _ _

/-- Borel measurability of `x ↦ empDisagreement f h x` for measurable concepts `f, h`. -/
theorem measurable_empDisagreement [MeasurableSpace X] {f h : Set X}
    (hf : MeasurableSet f) (hh : MeasurableSet h) :
    Measurable (empDisagreement f h : (Fin m → X) → ℝ) := by
  have heq : (empDisagreement f h : (Fin m → X) → ℝ) =
      fun x ↦ ProbabilityTheory.empiricalExpectation x (indicatorOfSupport (f ∆ h)) :=
    funext (empDisagreement_eq_empiricalExpectation f h)
  rw [heq]
  exact ProbabilityTheory.measurable_empiricalExpectation
    (measurable_one.indicator (hf.symmDiff hh))

/-- Empirical disagreement $\frac{1}{m}\sum_{i=1}^m |\mathbf{1}_{f_i}(x_i) - \mathbf{1}_h(x_i)|$
of a hypothesis $h$ against a sequence of target concepts $f_1, \dots, f_m$. -/
def sampleDisagreement (fSeq : Fin m → Set X) (h : Set X) (x : Fin m → X) : ℝ :=
  ((m : ℝ)⁻¹) * ∑ i : Fin m, |indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport h (x i)|

/-- Definitional expansion of `sampleDisagreement`. -/
lemma sampleDisagreement_def (fSeq : Fin m → Set X) (h : Set X) (x : Fin m → X) :
    sampleDisagreement fSeq h x =
      ((m : ℝ)⁻¹) * ∑ i : Fin m,
        |indicatorOfSupport (fSeq i) (x i) - indicatorOfSupport h (x i)| := rfl

/-- On a constant target sequence `fun _ ↦ f`, `sampleDisagreement` reduces to `empDisagreement`. -/
theorem sampleDisagreement_const (f h : Set X) (x : Fin m → X) :
    sampleDisagreement (fun _ : Fin m ↦ f) h x = empDisagreement f h x := rfl

/-- `sampleDisagreement` is nonnegative. -/
theorem sampleDisagreement_nonneg (fSeq : Fin m → Set X) (h : Set X) (x : Fin m → X) :
    0 ≤ sampleDisagreement fSeq h x := by
  rw [sampleDisagreement_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `sampleDisagreement` depends on `h` solely through the trace `{i : Fin m | x i ∈ h}`. -/
lemma sampleDisagreement_congr_trace (fSeq : Fin m → Set X) {h₁ h₂ : Set X} (x : Fin m → X)
    (htrace : ∀ i : Fin m, x i ∈ h₁ ↔ x i ∈ h₂) :
    sampleDisagreement fSeq h₁ x = sampleDisagreement fSeq h₂ x := by
  rw [sampleDisagreement_def, sampleDisagreement_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i ∈ h₁
  · have hi2 : x i ∈ h₂ := (htrace i).mp hi
    simp [hi, hi2]
  · have hi2 : x i ∉ h₂ := fun h ↦ hi ((htrace i).mpr h)
    simp [hi, hi2]

end EmpiricalDisagreement

/-! ### 3. Target Drift Bounds and Minimal Disagreement Hypothesis Set -/

section DriftAndMinDisagreement

variable {X : Type*}

/-- Average probabilistic disagreement $\mu = \frac{1}{m}\sum_{i=1}^m \mathrm{er}(f_i, f_{m+1})$
between the historical targets $f_1, \dots, f_m$ and the next target $f_{m+1}$. -/
def avgTargetDrift [MeasurableSpace X] (P : Measure X) {m : ℕ}
    (fSeq : Fin m → Set X) (fNext : Set X) : ℝ :=
  ((m : ℝ)⁻¹) * ∑ i : Fin m, probDisagreement P (fSeq i) fNext

/-- Definitional expansion of `avgTargetDrift`. -/
lemma avgTargetDrift_def [MeasurableSpace X] (P : Measure X) {m : ℕ}
    (fSeq : Fin m → Set X) (fNext : Set X) :
    avgTargetDrift P fSeq fNext =
      ((m : ℝ)⁻¹) * ∑ i : Fin m, probDisagreement P (fSeq i) fNext := rfl

/-- Structured target drift assumption: $0 < \underline{\mu} \le \mu \le \overline{\mu} < 1$,
bounding the average probability of disagreement between $f_1, \dots, f_m$ and $f_{m+1}$. -/
structure TargetDriftBounds [MeasurableSpace X] (P : Measure X) {m : ℕ}
    (fSeq : Fin m → Set X) (fNext : Set X) (μUnder μBar : ℝ) : Prop where
  /-- Positivity of the lower target-drift bound $\underline{\mu} > 0$. -/
  μUnder_pos : 0 < μUnder
  /-- Lower bound $\underline{\mu} \le \mu$ on the average target drift. -/
  μUnder_le : μUnder ≤ avgTargetDrift P fSeq fNext
  /-- Upper bound $\mu \le \overline{\mu}$ on the average target drift. -/
  le_μBar : avgTargetDrift P fSeq fNext ≤ μBar
  /-- Sub-unit upper bound $\overline{\mu} < 1$. -/
  μBar_lt_one : μBar < 1

/-- Minimal disagreement hypothesis set
$M_m = \arg\min_{h \in \mathcal{H}} \frac{1}{m}\sum_{i=1}^m
|\mathbf{1}_{f_i}(x_i) - \mathbf{1}_h(x_i)|$ of concepts in $\mathcal{H}$ minimizing empirical
disagreement on the labeled $m$-sample. -/
def minDisagreementSet {m : ℕ} (ℋ : Set (Set X)) (fSeq : Fin m → Set X) (x : Fin m → X) :
    Set (Set X) :=
  {h ∈ ℋ | ∀ h' ∈ ℋ, sampleDisagreement fSeq h x ≤ sampleDisagreement fSeq h' x}

/-- Definitional expansion of `minDisagreementSet`. -/
lemma minDisagreementSet_def {m : ℕ} (ℋ : Set (Set X)) (fSeq : Fin m → Set X) (x : Fin m → X) :
    minDisagreementSet ℋ fSeq x =
      {h ∈ ℋ | ∀ h' ∈ ℋ, sampleDisagreement fSeq h x ≤ sampleDisagreement fSeq h' x} := rfl

/-- Membership characterization for `minDisagreementSet`. -/
@[simp, grind =]
lemma mem_minDisagreementSet_iff {m : ℕ} {ℋ : Set (Set X)} {fSeq : Fin m → Set X}
    {x : Fin m → X} {h : Set X} :
    h ∈ minDisagreementSet ℋ fSeq x ↔
      h ∈ ℋ ∧ ∀ h' ∈ ℋ, sampleDisagreement fSeq h x ≤ sampleDisagreement fSeq h' x :=
  Iff.rfl

/-- Nonemptiness of `minDisagreementSet`: because `sampleDisagreement fSeq h x` depends on `h`
only through its finite trace in `ProbabilityTheory.tupleTrace ℋ x`, any nonempty concept class
$\mathcal{H}$ attains a minimum empirical disagreement on every $m$-sample. -/
theorem nonempty_minDisagreementSet {m : ℕ} {ℋ : Set (Set X)} (hℋ : ℋ.Nonempty)
    (fSeq : Fin m → Set X) (x : Fin m → X) :
    (minDisagreementSet ℋ fSeq x).Nonempty := by
  let _ := Classical.propDecidable
  let tr : Finset (Finset (Fin m)) := ProbabilityTheory.tupleTrace ℋ x
  have htr : tr.Nonempty := ProbabilityTheory.tupleTrace_nonempty_iff.mpr hℋ
  let score : Finset (Fin m) → ℝ := fun s ↦
    ((m : ℝ)⁻¹) * ∑ i : Fin m,
      |indicatorOfSupport (fSeq i) (x i) - (if i ∈ s then (1 : ℝ) else 0)|
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := Finset.exists_min_image tr score htr
  obtain ⟨h₀, hh₀_mem, hh₀_iff⟩ := ProbabilityTheory.mem_tupleTrace_iff.mp hs₀_mem
  have hscore_eq : ∀ h ∈ ℋ,
      sampleDisagreement fSeq h x =
        score (Finset.univ.filter fun i : Fin m ↦ x i ∈ h) := fun h _ ↦ by
    rw [sampleDisagreement_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ∈ h <;> simp [hi]
  refine ⟨h₀, hh₀_mem, fun h' hh' ↦ ?_⟩
  have hs' : (Finset.univ.filter fun i : Fin m ↦ x i ∈ h') ∈ tr :=
    ProbabilityTheory.filter_mem_tupleTrace hh' x
  have hs₀_eq : Finset.univ.filter (fun i : Fin m ↦ x i ∈ h₀) = s₀ := by
    ext i
    simp [hh₀_iff i]
  rw [hscore_eq h₀ hh₀_mem, hs₀_eq, hscore_eq h' hh']
  exact hs₀_min _ hs'

/-- Nonemptiness of `minDisagreementSet` together with the Sauer–Shelah–Perles trace cardinality
bound $|\mathcal{H}|_x| \le \sum_{k=0}^d \binom{m}{k}$ when `HasVCDimLe ℋ d`. -/
theorem nonempty_minDisagreementSet_of_hasVCDimLe {m d : ℕ} {ℋ : Set (Set X)} (hℋ : ℋ.Nonempty)
    (hvc : ProbabilityTheory.HasVCDimLe ℋ d) (fSeq : Fin m → Set X) (x : Fin m → X) :
    (minDisagreementSet ℋ fSeq x).Nonempty ∧
      (ProbabilityTheory.tupleTrace ℋ x).card ≤
        ∑ k ∈ Finset.range (d + 1), m.choose k :=
  ⟨nonempty_minDisagreementSet hℋ fSeq x, by
    simpa using hvc.card_tupleTrace_le_sum_choose x⟩

end DriftAndMinDisagreement

end Papers.arxiv_2408_04406
