module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, H. Vincent Poor,
   "PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
   arXiv:2401.13202, https://arxiv.org/abs/2401.13202. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, Wenyi Zhang, and H. Vincent Poor,
"PAC Learnability for Reliable Communication over Discrete Memoryless Channels",
arXiv:2401.13202 (v1), https://arxiv.org/abs/2401.13202.
Original paper copyright (c) 2024 the author(s), licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2401.13202/README.md.
-/

public import Papers.arxiv_2401_13202.Formulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.McDiarmid.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Miller–Madow Entropy Estimation and Non-Asymptotic Error Bounds

Formalization of the Miller–Madow corrected discrete entropy estimator and its non-asymptotic bias,
bounded-differences, and McDiarmid concentration error bounds (Lemma 4) from Section III and
Appendix A of Jiakun Liu, Wenyi Zhang, and H. Vincent Poor, *PAC Learnability for Reliable
Communication over Discrete Memoryless Channels* (`arXiv:2401.13202v1`).

Specifically, this module develops:
- The Miller–Madow corrected entropy estimator `millerMadowEntropy z l`
  ($\hat{H}_{\mathrm{MM}}(\mathbf{z}, l) = -\sum_{x : N(x \mid \mathbf{z}) > 0}
  \frac{N(x \mid \mathbf{z})}{n} \log_2 \frac{N(x \mid \mathbf{z})}{n} +
  \frac{l - 1}{2 n} \log_2 e$) and its unfiltered full-alphabet sum representation
  `millerMadowEntropy_eq_neg_sum_univ_add`.
- The logarithmic inequality `logb_one_add_card_sub_one_div_le`, the Paninski non-asymptotic
  plug-in entropy bias bounds `neg_logb_one_add_card_sub_one_div_le_bias_millerMadowEntropy` and
  `bias_millerMadowEntropy_le_zero`, the resulting Miller–Madow bias bound
  `abs_expectation_millerMadowEntropy_sub_pmfEntropyBase_le`, the coordinatewise
  bounded-differences bound `abs_millerMadowEntropy_sub_le` ($2 \log_2 n / n$ for $n \ge 2$), the
  McDiarmid deviation bound `one_sub_le_prob_abs_millerMadowEntropy_sub_expectation_le`, and the
  combined high-probability estimation error bound `one_sub_le_prob_abs_millerMadowEntropy_sub_le`.

## Main declarations

- `Papers.«arxiv-2401.13202».millerMadowEntropy`,
  `Papers.«arxiv-2401.13202».millerMadowEntropy_def`,
  `Papers.«arxiv-2401.13202».millerMadowEntropy_eq_neg_sum_univ_add`.
- `Papers.«arxiv-2401.13202».logb_one_add_card_sub_one_div_le`,
  `Papers.«arxiv-2401.13202».neg_logb_one_add_card_sub_one_div_le_bias_millerMadowEntropy`,
  `Papers.«arxiv-2401.13202».bias_millerMadowEntropy_le_zero`,
  `Papers.«arxiv-2401.13202».abs_expectation_millerMadowEntropy_sub_pmfEntropyBase_le`,
  `Papers.«arxiv-2401.13202».abs_millerMadowEntropy_sub_le`,
  `Papers.«arxiv-2401.13202».one_sub_le_prob_abs_millerMadowEntropy_sub_expectation_le`,
  `Papers.«arxiv-2401.13202».one_sub_le_prob_abs_millerMadowEntropy_sub_le`.

## Source correspondence

In `arXiv:2401.13202v1`:
- `sections/results.tex` (lines 142–148):
  `millerMadowEntropy`, `millerMadowEntropy_def`, `millerMadowEntropy_eq_neg_sum_univ_add`.
- `sections/lemmaproofs.tex` (`\label{lem:lemmaproofs.eeerror}`, `\label{e:lemmaproofs.eeerror}`)
  and `subsections/lemmaproofs-eeerror.tex` (`\label{u:lemmaproofs.eeerror}`,
  `\label{e:lemmaproofs.eeerror.bias}`, `\label{e:lemmaproofs.eeerror.deviation}`,
  `\label{e:lemmaproofs.eeerror.logbound}`):
  `logb_one_add_card_sub_one_div_le`,
  `neg_logb_one_add_card_sub_one_div_le_bias_millerMadowEntropy`,
  `bias_millerMadowEntropy_le_zero`,
  `abs_expectation_millerMadowEntropy_sub_pmfEntropyBase_le`,
  `abs_millerMadowEntropy_sub_le`,
  `one_sub_le_prob_abs_millerMadowEntropy_sub_expectation_le`,
  `one_sub_le_prob_abs_millerMadowEntropy_sub_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_13202

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Miller–Madow corrected discrete entropy estimator (`sections/results.tex`) -/

section MillerMadowDef

variable {Z : Type*} [DecidableEq Z] [Fintype Z] {n : ℕ}

/-- Miller–Madow corrected base-$2$ discrete entropy estimator
$$\hat{H}_{\mathrm{MM}}(\mathbf{z}, l) =
  -\sum_{x \in Z,\, N(x \mid \mathbf{z}) > 0}
    \frac{N(x \mid \mathbf{z})}{n} \log_2 \frac{N(x \mid \mathbf{z})}{n}
  + \frac{l - 1}{2 n} \log_2 e$$
for a sample sequence `z : Fin n → Z` and alphabet size parameter `l : ℕ`. -/
def millerMadowEntropy (z : Fin n → Z) (l : ℕ) : ℝ :=
  - (∑ x : Z with 0 < occurrenceNumber x z,
      ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
        Real.logb 2 ((occurrenceNumber x z : ℝ) / (n : ℝ))) +
    ((l : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1)

/-- Definitional unfolding of `millerMadowEntropy`. -/
lemma millerMadowEntropy_def (z : Fin n → Z) (l : ℕ) :
    millerMadowEntropy z l =
      - (∑ x : Z with 0 < occurrenceNumber x z,
          ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
            Real.logb 2 ((occurrenceNumber x z : ℝ) / (n : ℝ))) +
        ((l : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) := rfl

/-- Unfiltered full-alphabet sum representation of `millerMadowEntropy`: since `0 / n * log₂(0 / n)`
vanishes, restricting the sum to `0 < occurrenceNumber x z` equals summing over all `x : Z`. -/
theorem millerMadowEntropy_eq_neg_sum_univ_add (z : Fin n → Z) (l : ℕ) :
    millerMadowEntropy z l =
      - (∑ x : Z,
          ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
            Real.logb 2 ((occurrenceNumber x z : ℝ) / (n : ℝ))) +
        ((l : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) := by
  rw [millerMadowEntropy_def, Finset.sum_filter]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with h
  · rfl
  · have hx0 : occurrenceNumber x z = 0 := Nat.eq_zero_of_not_pos h
    simp [hx0]

end MillerMadowDef

/-! ### Bias, bounded differences, and McDiarmid error bound for Miller–Madow entropy estimation
(`lem:lemmaproofs.eeerror`, `subsections/lemmaproofs-eeerror.tex`) -/

section MillerMadowErrorBound

variable {Z : Type*}

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_exp_one : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
  rw [Real.logb, Real.log_exp]

private lemma toMeasure_pmf_pi_eq_measure_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  rw [(PMF.pi p).toMeasure_eq_iff_eq_toPMF (Measure.pi fun i ↦ (p i).toMeasure)]
  ext s
  rw [Measure.toPMF_apply, PMF.pi_apply]
  have hsing : ({s} : Set (∀ i, α i)) = Set.univ.pi fun i ↦ {s i} := by
    ext s'
    simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    ((p i).toMeasure_apply_singleton (s i) (measurableSet_singleton (s i))).symm

private lemma toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i)) (E : Set (∀ i, α i)) :
    ((PMF.pi p).toOuterMeasure E).toReal =
      (Measure.pi fun i ↦ (p i).toMeasure).real E := by
  rw [← (PMF.pi p).toMeasure_apply_eq_toOuterMeasure E, toMeasure_pmf_pi_eq_measure_pi p,
    measureReal_def]

/-- Logarithmic upper bound $\log_2\bigl(1 + \frac{|Z| - 1}{n}\bigr) \le \log_2(e)
\frac{|Z| - 1}{n}$ for any nonempty finite alphabet `Z` and positive sample size `0 < n`. -/
theorem logb_one_add_card_sub_one_div_le [Fintype Z] [Nonempty Z] {n : ℕ} (hn : 0 < n) :
    Real.logb 2 (1 + ((Fintype.card Z : ℝ) - 1) / (n : ℝ)) ≤
      Real.logb 2 (Real.exp 1) * (((Fintype.card Z : ℝ) - 1) / (n : ℝ)) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set u : ℝ := ((Fintype.card Z : ℝ) - 1) / (n : ℝ)
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) hn_pos.le
  have hlog : Real.log (1 + u) ≤ u := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith
  rw [Real.logb, logb_two_exp_one, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hlog log_two_pos.le

/-- Single-coordinate indicator expectation under `q.toMeasure`. -/
private lemma integral_indicator_eq_toReal [Finite Z] [DecidableEq Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (q : PMF Z) (x : Z) :
    (∫ a : Z, (if a = x then (1 : ℝ) else 0) ∂q.toMeasure) = (q x).toReal := by
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [PMF.integral_eq_sum, Finset.sum_eq_single x]
  · simp
  · intro a _ hax; simp [hax]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- First moment of the symbol occurrence count `occurrenceNumber x z` under `(PMF.pi (fun _ ↦ q))`:
`∑ z, (q^n z).toReal * occurrenceNumber x z = n * (q x).toReal`. -/
private lemma sum_pi_toReal_mul_occurrenceNumber [Fintype Z] [DecidableEq Z]
    (q : PMF Z) {n : ℕ} (x : Z) :
    (∑ z : Fin n → Z, ((PMF.pi fun _ : Fin n ↦ q) z).toReal * (occurrenceNumber x z : ℝ)) =
      (n : ℝ) * (q x).toReal := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let Q : PMF (Fin n → Z) := PMF.pi fun _ : Fin n ↦ q
  set μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ q.toMeasure
  have hint :
      (∑ z : Fin n → Z, (Q z).toReal * (occurrenceNumber x z : ℝ)) =
        ∫ z : Fin n → Z, (occurrenceNumber x z : ℝ) ∂μ := by
    dsimp [μ]
    rw [← toMeasure_pmf_pi_eq_measure_pi, Q.integral_eq_sum]
    simp [smul_eq_mul]
  rw [hint]
  let ind : Fin n → (Fin n → Z) → ℝ := fun i z ↦ if z i = x then 1 else 0
  have hocc : (fun z : Fin n → Z ↦ (occurrenceNumber x z : ℝ)) =
      fun z ↦ ∑ i : Fin n, ind i z := by
    funext z
    rw [occurrenceNumber_eq_sum_ite, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [ind]; split_ifs <;> simp
  rw [hocc]
  have hsum :
      (∫ z : Fin n → Z, (∑ i : Fin n, ind i z) ∂μ) =
        ∑ i : Fin n, ∫ z : Fin n → Z, ind i z ∂μ := by
    simp_rw [integral_fintype .of_finite, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum]
  have hcoord : ∀ i : Fin n, (∫ z : Fin n → Z, ind i z ∂μ) = (q x).toReal := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ q.toMeasure) i
    have hcomp :
        (∫ z : Fin n → Z, ind i z ∂μ) = ∫ a : Z, (if a = x then (1 : ℝ) else 0) ∂q.toMeasure := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    exact hcomp.trans (integral_indicator_eq_toReal q x)
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Second moment of the symbol occurrence count `occurrenceNumber x z` under `PMF.pi (fun _ ↦ q)`:
`∑ z, (q^n z).toReal * (N(x | z))^2 = n^2 * (q x).toReal^2 + n * (q x).toReal * (1 - (q x).toReal)`.
-/
private lemma sum_pi_toReal_mul_occurrenceNumber_sq [Fintype Z] [DecidableEq Z]
    (q : PMF Z) {n : ℕ} (x : Z) :
    (∑ z : Fin n → Z, ((PMF.pi fun _ : Fin n ↦ q) z).toReal * (occurrenceNumber x z : ℝ) ^ 2) =
      (n : ℝ) ^ 2 * (q x).toReal ^ 2 + (n : ℝ) * (q x).toReal * (1 - (q x).toReal) := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let Q : PMF (Fin n → Z) := PMF.pi fun _ : Fin n ↦ q
  set μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ q.toMeasure
  have hint :
      (∑ z : Fin n → Z, (Q z).toReal * (occurrenceNumber x z : ℝ) ^ 2) =
        ∫ z : Fin n → Z, (occurrenceNumber x z : ℝ) ^ 2 ∂μ := by
    dsimp [μ]
    rw [← toMeasure_pmf_pi_eq_measure_pi, Q.integral_eq_sum]
    simp [smul_eq_mul]
  rw [hint]
  let ind : Fin n → (Fin n → Z) → ℝ := fun i z ↦ if z i = x then 1 else 0
  have hocc_sq : (fun z : Fin n → Z ↦ (occurrenceNumber x z : ℝ) ^ 2) =
      fun z ↦ ∑ i : Fin n, ∑ j : Fin n, ind i z * ind j z := by
    funext z
    have h1 : (occurrenceNumber x z : ℝ) = ∑ i : Fin n, ind i z := by
      rw [occurrenceNumber_eq_sum_ite, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [ind]; split_ifs <;> simp
    rw [h1, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [hocc_sq]
  have hsum :
      (∫ z : Fin n → Z, (∑ i : Fin n, ∑ j : Fin n, ind i z * ind j z) ∂μ) =
        ∑ i : Fin n, ∑ j : Fin n, ∫ z : Fin n → Z, ind i z * ind j z ∂μ := by
    simp_rw [integral_fintype .of_finite, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hsum]
  have hpair : ∀ i j : Fin n,
      (∫ z : Fin n → Z, ind i z * ind j z ∂μ) =
        (q x).toReal ^ 2 + if j = i then (q x).toReal - (q x).toReal ^ 2 else 0 := by
    intro i j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, add_sub_cancel]
      have hsq : (fun z : Fin n → Z ↦ ind j z * ind j z) = ind j := by
        funext z; dsimp [ind]; split_ifs <;> ring
      rw [hsq]
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ q.toMeasure) j
      have hcomp :
          (∫ z : Fin n → Z, ind j z ∂μ) =
            ∫ a : Z, (if a = x then (1 : ℝ) else 0) ∂q.toMeasure := by
        rw [← hmp.map_eq,
          integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      exact hcomp.trans (integral_indicator_eq_toReal q x)
    · simp only [hji, ↓reduceIte, add_zero]
      have hij : i ≠ j := Ne.symm hji
      have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin n ↦ q.toMeasure) hij
      let φ : Z → ℝ := fun a ↦ if a = x then 1 else 0
      have hcomp :
          (∫ z : Fin n → Z, ind i z * ind j z ∂μ) =
            ∫ p : Z × Z, φ p.1 * φ p.2 ∂(q.toMeasure.prod q.toMeasure) := by
        rw [← hmp.map_eq,
          integral_map hmp.measurable.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
      rw [hcomp, integral_prod_mul φ φ, integral_indicator_eq_toReal q x, sq]
  simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Expectations of linear combinations over `PMF.pi (fun _ ↦ q)`: if
`0 < (PMF.pi (fun _ ↦ q) z).toReal` and `0 < occurrenceNumber x z`, then `0 < (q x).toReal`. -/
private lemma toReal_pos_of_pi_pos_of_occurrenceNumber_pos [DecidableEq Z]
    {q : PMF Z} {n : ℕ} {z : Fin n → Z} {x : Z}
    (hz : 0 < ((PMF.pi fun _ : Fin n ↦ q) z).toReal) (hx : 0 < occurrenceNumber x z) :
    0 < (q x).toReal := by
  obtain ⟨i, rfl⟩ := occurrenceNumber_pos_iff.mp hx
  have hprod_ne : (∏ j : Fin n, q (z j)) ≠ 0 := by
    intro h0
    rw [PMF.pi_apply, h0, ENNReal.toReal_zero] at hz
    exact lt_irrefl 0 hz
  have hqi_ne : q (z i) ≠ 0 := (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  exact ENNReal.toReal_pos hqi_ne (q.apply_ne_top (z i))

/-- Empirical plug-in entropy identity: subtracting the Miller–Madow bias correction from the
expected `millerMadowEntropy` leaves the expected empirical plug-in entropy. -/
private lemma sum_millerMadowEntropy_sub_correction [Fintype Z] [DecidableEq Z]
    (q : PMF Z) {n : ℕ} (l : ℕ) :
    (∑ z : Fin n → Z, ((PMF.pi fun _ : Fin n ↦ q) z).toReal * millerMadowEntropy z l) -
        ((l : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) =
      ∑ z : Fin n → Z, ((PMF.pi fun _ : Fin n ↦ q) z).toReal *
        (- ∑ x : Z, ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
          Real.logb 2 ((occurrenceNumber x z : ℝ) / (n : ℝ))) := by
  simp_rw [millerMadowEntropy_eq_neg_sum_univ_add, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, (PMF.pi fun _ : Fin n ↦ q).sum_toReal_eq_one, one_mul,
    add_sub_cancel_right]

/-- Cross-entropy expectation identity:
`∑ z, (q^n z).toReal * (- ∑ x, (N(x | z) / n) * log₂ (q x)) = pmfEntropyBase 2 q` when `0 < n`. -/
private lemma sum_pi_cross_entropy_eq_pmfEntropyBase [Fintype Z] [DecidableEq Z]
    (q : PMF Z) {n : ℕ} (hn : 0 < n) :
    (∑ z : Fin n → Z, ((PMF.pi fun _ : Fin n ↦ q) z).toReal *
      (- ∑ x : Z, ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.logb 2 (q x).toReal)) =
      pmfEntropyBase 2 q := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ x : Z,
      (∑ z : Fin n → Z, ((PMF.pi fun _ : Fin n ↦ q) z).toReal *
        (- (((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.logb 2 (q x).toReal))) =
        Real.negMulLog (q x).toReal / Real.log 2 := fun x ↦ by
    have hfactor :
        (∑ z : Fin n → Z, ((PMF.pi fun _ : Fin n ↦ q) z).toReal *
          (- (((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.logb 2 (q x).toReal))) =
          (- (Real.logb 2 (q x).toReal / (n : ℝ))) *
            ∑ z : Fin n → Z,
              ((PMF.pi fun _ : Fin n ↦ q) z).toReal * (occurrenceNumber x z : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hfactor, sum_pi_toReal_mul_occurrenceNumber, Real.negMulLog_def, Real.logb]
    have := hn_pos.ne'
    field_simp
  simp_rw [hterm, ← Finset.sum_div, pmfEntropyBase_def, Nat.cast_ofNat]

/-- **Upper non-asymptotic bias bound for the plug-in / Miller–Madow entropy estimator**:
for every `q : PMF Z` and `0 < n`, the expected empirical plug-in entropy never exceeds the true
Shannon entropy `pmfEntropyBase 2 q`:
$$\mathbb{E}[\hat{H}_{\mathrm{MM}}(Z^n, |Z|)] - \frac{|Z| - 1}{2 n} \log_2 e - H_2(q) \le 0.$$ -/
theorem bias_millerMadowEntropy_le_zero [Fintype Z] [DecidableEq Z]
    (q : PMF Z) {n : ℕ} (hn : 0 < n) :
    (∑ z : Fin n → Z,
        ((PMF.pi fun _ : Fin n ↦ q) z).toReal * millerMadowEntropy z (Fintype.card Z)) -
      ((Fintype.card Z : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) -
      pmfEntropyBase 2 q ≤ 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [sum_millerMadowEntropy_sub_correction, ← sum_pi_cross_entropy_eq_pmfEntropyBase q hn,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun z _ ↦ ?_
  set pz : ℝ := ((PMF.pi fun _ : Fin n ↦ q) z).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := (PMF.pi fun _ : Fin n ↦ q) z)) with hpz0 | hpz
  · simp [pz, ← hpz0]
  · rw [← mul_sub]
    refine mul_nonpos_of_nonneg_of_nonpos hpz.le ?_
    rw [neg_sub_neg, ← Finset.sum_sub_distrib]
    have hpoint : ∀ x : Z,
        ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.log (q x).toReal -
          ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
            Real.log ((occurrenceNumber x z : ℝ) / (n : ℝ)) ≤
          (q x).toReal - (occurrenceNumber x z : ℝ) / (n : ℝ) := fun x ↦ by
      rcases Nat.eq_zero_or_pos (occurrenceNumber x z) with hx0 | hx_pos
      · simp [hx0, ENNReal.toReal_nonneg]
      · have hqx_pos : 0 < (q x).toReal := toReal_pos_of_pi_pos_of_occurrenceNumber_pos hpz hx_pos
        set pHat : ℝ := (occurrenceNumber x z : ℝ) / (n : ℝ)
        have hpHat_pos : 0 < pHat := div_pos (Nat.cast_pos.mpr hx_pos) hn_pos
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqx_pos hpHat_pos)
        rw [Real.log_div hqx_pos.ne' hpHat_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpHat_pos.le
        have hsimp : pHat * ((q x).toReal / pHat - 1) = (q x).toReal - pHat := by
          have := hpHat_pos.ne'
          field_simp
        linarith
    have hsum_log :
        (∑ x : Z,
          (((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.log (q x).toReal -
            ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
              Real.log ((occurrenceNumber x z : ℝ) / (n : ℝ)))) ≤ 0 := by
      refine (Finset.sum_le_sum fun x _ ↦ hpoint x).trans_eq ?_
      rw [Finset.sum_sub_distrib, q.sum_toReal_eq_one, ← Finset.sum_div,
        ← Nat.cast_sum, sum_occurrenceNumber_eq, div_self hn_pos.ne', sub_self]
    have hdiv := div_le_div_of_nonneg_right hsum_log log_two_pos.le
    rw [zero_div, Finset.sum_div] at hdiv
    refine le_trans (le_of_eq ?_) hdiv
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.logb, Real.logb]
    ring

/-- **Lower non-asymptotic bias bound for the plug-in / Miller–Madow entropy estimator**:
for every `q : PMF Z` and `0 < n`,
$$-\log_2\left(1 + \frac{|Z| - 1}{n}\right) \le
  \mathbb{E}[\hat{H}_{\mathrm{MM}}(Z^n, |Z|)] - \frac{|Z| - 1}{2 n} \log_2 e - H_2(q).$$ -/
theorem neg_logb_one_add_card_sub_one_div_le_bias_millerMadowEntropy [Fintype Z] [DecidableEq Z]
    (q : PMF Z) {n : ℕ} (hn : 0 < n) :
    - Real.logb 2 (1 + ((Fintype.card Z : ℝ) - 1) / (n : ℝ)) ≤
      (∑ z : Fin n → Z,
          ((PMF.pi fun _ : Fin n ↦ q) z).toReal * millerMadowEntropy z (Fintype.card Z)) -
        ((Fintype.card Z : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) -
        pmfEntropyBase 2 q := by
  obtain ⟨x₀, _⟩ := q.support_nonempty
  have _ : Nonempty Z := ⟨x₀⟩
  have hcard : (1 : ℝ) ≤ (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set B : ℝ := 1 + ((Fintype.card Z : ℝ) - 1) / (n : ℝ)
  have hB_pos : 0 < B := by
    dsimp [B]
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by linarith) hn_pos.le)
  let Q : PMF (Fin n → Z) := PMF.pi fun _ : Fin n ↦ q
  let S : Finset Z := Finset.univ.filter fun x : Z ↦ 0 < (q x).toReal
  -- Pointwise upper bound on the KL divergence minus `log B` for each `z` in the support of `Q`.
  have hpoint_z : ∀ z : Fin n → Z,
      (Q z).toReal *
        ((∑ x : Z,
          (((occurrenceNumber x z : ℝ) / (n : ℝ)) *
              Real.log ((occurrenceNumber x z : ℝ) / (n : ℝ)) -
            ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.log (q x).toReal)) -
          Real.log B) ≤
      (Q z).toReal *
        ((1 / B) * (∑ x ∈ S, ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal) - 1) := by
    intro z
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q z)) with hQz0 | hQz_pos
    · simp [← hQz0]
    · refine mul_le_mul_of_nonneg_left ?_ hQz_pos.le
      have hsum_pHat : (∑ x : Z, (occurrenceNumber x z : ℝ) / (n : ℝ)) = 1 := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_occurrenceNumber_eq, div_self hn_pos.ne']
      let d : Z → ℝ := fun x ↦
        ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
            Real.log ((occurrenceNumber x z : ℝ) / (n : ℝ)) -
          ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.log (q x).toReal
      have hterm_le : ∀ x : Z,
          d x - ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.log B ≤
          (if 0 < (q x).toReal then
              ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (B * (q x).toReal)
            else 0) -
            (occurrenceNumber x z : ℝ) / (n : ℝ) := fun x ↦ by
        dsimp [d]
        rcases Nat.eq_zero_or_pos (occurrenceNumber x z) with hx0 | hx_pos
        · split_ifs <;> simp [hx0]
        · have hqx_pos : 0 < (q x).toReal :=
            toReal_pos_of_pi_pos_of_occurrenceNumber_pos hQz_pos hx_pos
          simp only [hqx_pos, ↓reduceIte]
          set pHat : ℝ := (occurrenceNumber x z : ℝ) / (n : ℝ)
          have hpHat_pos : 0 < pHat := div_pos (Nat.cast_pos.mpr hx_pos) hn_pos
          have hlog := Real.log_le_sub_one_of_pos (div_pos hpHat_pos (mul_pos hB_pos hqx_pos))
          rw [Real.log_div hpHat_pos.ne' (mul_pos hB_pos hqx_pos).ne',
            Real.log_mul hB_pos.ne' hqx_pos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hpHat_pos.le
          have hsimp : pHat * (pHat / (B * (q x).toReal)) = pHat ^ 2 / (B * (q x).toReal) := by
            ring
          linarith
      have hfilter_eq :
          (∑ x : Z,
            if 0 < (q x).toReal then
              ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (B * (q x).toReal)
            else 0) =
          (1 / B) * ∑ x ∈ S, ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      calc
        (∑ x : Z, d x) - Real.log B
          = ∑ x : Z, (d x - ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.log B) := by
            symm
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_pHat, one_mul]
        _ ≤ ∑ x : Z,
            ((if 0 < (q x).toReal then
                ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (B * (q x).toReal)
              else 0) -
              (occurrenceNumber x z : ℝ) / (n : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦ hterm_le x
        _ = (1 / B) * (∑ x ∈ S, ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal) - 1 := by
            rw [Finset.sum_sub_distrib, hsum_pHat, hfilter_eq]
  -- Compute the expectation of the right-hand side over `z : Fin n → Z`.
  have hsum_rhs :
      (∑ z : Fin n → Z, (Q z).toReal *
        ((1 / B) * (∑ x ∈ S, ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal) - 1)) ≤
        0 := by
    have hchi2 :
        (∑ z : Fin n → Z, (Q z).toReal *
          (∑ x ∈ S, ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal)) =
        (∑ x ∈ S, (q x).toReal) + ((S.card : ℝ) - ∑ x ∈ S, (q x).toReal) / (n : ℝ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ x ∈ S,
          (∑ z : Fin n → Z, (Q z).toReal *
            (((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal)) =
          (q x).toReal + (1 - (q x).toReal) / (n : ℝ) := fun x hx ↦ by
        have hqx_pos : 0 < (q x).toReal := (Finset.mem_filter.mp hx).2
        have hfactor :
            (∑ z : Fin n → Z, (Q z).toReal *
              (((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal)) =
            (1 / ((n : ℝ) ^ 2 * (q x).toReal)) *
              ∑ z : Fin n → Z, (Q z).toReal * (occurrenceNumber x z : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
        rw [hfactor, sum_pi_toReal_mul_occurrenceNumber_sq]
        have := hn_pos.ne'
        have := hqx_pos.ne'
        field_simp
      rw [Finset.sum_congr rfl hcoord, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_S_eq_one : (∑ x ∈ S, (q x).toReal) = 1 := by
      rw [← q.sum_toReal_eq_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with h
      · rfl
      · exact le_antisymm ENNReal.toReal_nonneg (not_lt.mp h)
    have hScard_le : (S.card : ℝ) ≤ (Fintype.card Z : ℝ) := by
      exact_mod_cast Finset.card_le_univ S
    have hchi2_le_B :
        (∑ z : Fin n → Z, (Q z).toReal *
          (∑ x ∈ S, ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal)) ≤ B := by
      rw [hchi2, hsum_S_eq_one]
      dsimp [B]
      exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) hn_pos.le) 1
    have hexpand :
        (∑ z : Fin n → Z, (Q z).toReal *
          ((1 / B) * (∑ x ∈ S, ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal) - 1)) =
        (1 / B) * (∑ z : Fin n → Z, (Q z).toReal *
          (∑ x ∈ S, ((occurrenceNumber x z : ℝ) / (n : ℝ)) ^ 2 / (q x).toReal)) - 1 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Q.sum_toReal_eq_one, ← mul_assoc,
        mul_comm ((Q _).toReal) (1 / B), mul_assoc, ← Finset.mul_sum]
    rw [hexpand]
    have hdiv := mul_le_mul_of_nonneg_left hchi2_le_B (one_div_nonneg.mpr hB_pos.le)
    rw [one_div_mul_cancel hB_pos.ne'] at hdiv
    linarith
  have hsum_lhs_le :
      (∑ z : Fin n → Z, (Q z).toReal *
        ((∑ x : Z,
          (((occurrenceNumber x z : ℝ) / (n : ℝ)) *
              Real.log ((occurrenceNumber x z : ℝ) / (n : ℝ)) -
            ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.log (q x).toReal)) -
          Real.log B)) ≤ 0 :=
    (Finset.sum_le_sum fun z _ ↦ hpoint_z z).trans hsum_rhs
  have hdiv2 := div_le_div_of_nonneg_right hsum_lhs_le log_two_pos.le
  rw [zero_div] at hdiv2
  rw [sum_millerMadowEntropy_sub_correction, ← sum_pi_cross_entropy_eq_pmfEntropyBase q hn]
  have hrew :
      (∑ z : Fin n → Z, (Q z).toReal *
        ((∑ x : Z,
          (((occurrenceNumber x z : ℝ) / (n : ℝ)) *
              Real.log ((occurrenceNumber x z : ℝ) / (n : ℝ)) -
            ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.log (q x).toReal)) -
          Real.log B)) / Real.log 2 =
      - ((∑ z : Fin n → Z, (Q z).toReal *
          (- ∑ x : Z, ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
            Real.logb 2 ((occurrenceNumber x z : ℝ) / (n : ℝ)))) -
        (∑ z : Fin n → Z, (Q z).toReal *
          (- ∑ x : Z, ((occurrenceNumber x z : ℝ) / (n : ℝ)) * Real.logb 2 (q x).toReal))) -
        Real.logb 2 B := by
    have h1 :
        (∑ z : Fin n → Z, (Q z).toReal * Real.log B) / Real.log 2 = Real.logb 2 B := by
      rw [← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul, Real.logb]
    simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div, h1, Finset.sum_div]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← mul_sub, ← mul_neg, mul_div_assoc]
    congr 1
    have hneg :
        - (- (∑ x : Z, ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
              Real.logb 2 ((occurrenceNumber x z : ℝ) / (n : ℝ))) -
            - (∑ x : Z, ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
              Real.logb 2 (q x).toReal)) =
          (∑ x : Z, ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
              Real.logb 2 ((occurrenceNumber x z : ℝ) / (n : ℝ))) -
            (∑ x : Z, ((occurrenceNumber x z : ℝ) / (n : ℝ)) *
              Real.logb 2 (q x).toReal) := by
      ring
    rw [hneg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.logb, Real.logb]
    ring
  linarith

/-- **Absolute bias bound for the Miller–Madow corrected entropy estimator**:
for every `q : PMF Z` and `0 < n`,
$$\bigl|\mathbb{E}[\hat{H}_{\mathrm{MM}}(Z^n, |Z|)] - H_2(q)\bigr| \le
  \frac{|Z| - 1}{2 n} \log_2 e.$$ -/
theorem abs_expectation_millerMadowEntropy_sub_pmfEntropyBase_le [Fintype Z] [DecidableEq Z]
    (q : PMF Z) {n : ℕ} (hn : 0 < n) :
    |(∑ z : Fin n → Z,
        ((PMF.pi fun _ : Fin n ↦ q) z).toReal * millerMadowEntropy z (Fintype.card Z)) -
      pmfEntropyBase 2 q| ≤
      ((Fintype.card Z : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) := by
  obtain ⟨x₀, _⟩ := q.support_nonempty
  have _ : Nonempty Z := ⟨x₀⟩
  have hlow := neg_logb_one_add_card_sub_one_div_le_bias_millerMadowEntropy q hn
  have hhigh := bias_millerMadowEntropy_le_zero q hn
  have hlog := logb_one_add_card_sub_one_div_le (Z := Z) hn
  have h2c :
      Real.logb 2 (Real.exp 1) * (((Fintype.card Z : ℝ) - 1) / (n : ℝ)) =
        2 * (((Fintype.card Z : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1)) := by
    ring
  rw [abs_le]
  constructor <;> linarith

/-- Discrete step oscillation bound for `- p * log₂ p`: for `2 ≤ n` and `c < n`,
$$\left|\frac{c + 1}{n} \log_2 \frac{c + 1}{n} - \frac{c}{n} \log_2 \frac{c}{n}\right| \le
  \frac{\log_2 n}{n}.$$ -/
private lemma abs_div_mul_logb_succ_sub_le {n : ℕ} (hn : 2 ≤ n) {c : ℕ} (hc : c < n) :
    |(((c + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.logb 2 (((c + 1 : ℕ) : ℝ) / (n : ℝ)) -
      ((c : ℝ) / (n : ℝ)) * Real.logb 2 ((c : ℝ) / (n : ℝ))| ≤
      Real.logb 2 (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have h0 :
        (((0 + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.logb 2 (((0 + 1 : ℕ) : ℝ) / (n : ℝ)) -
          (((0 : ℕ) : ℝ) / (n : ℝ)) * Real.logb 2 (((0 : ℕ) : ℝ) / (n : ℝ)) =
        - (Real.logb 2 (n : ℝ) / (n : ℝ)) := by
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, zero_div, zero_mul, sub_zero,
        Real.logb, one_div, Real.log_inv]
      ring
    rw [h0, abs_neg,
      abs_of_nonneg (div_nonneg (Real.logb_nonneg (by norm_num) hn_gt1.le) hn_pos.le)]
  · have hc_real : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
    have hc_pos_real : (0 : ℝ) < (c : ℝ) := zero_lt_one.trans_le hc_real
    have hc1_pos : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
    have hc1_le_n : ((c + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc
    set A : ℝ := Real.log (((c + 1 : ℕ) : ℝ) / (n : ℝ))
    set B : ℝ := (c : ℝ) * Real.log (((c + 1 : ℕ) : ℝ) / (c : ℝ))
    have hident :
        (((c + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.logb 2 (((c + 1 : ℕ) : ℝ) / (n : ℝ)) -
          ((c : ℝ) / (n : ℝ)) * Real.logb 2 ((c : ℝ) / (n : ℝ)) =
        (A + B) / ((n : ℝ) * Real.log 2) := by
      dsimp [A, B]
      rw [Real.logb, Real.logb, Real.log_div hc1_pos.ne' hn_pos.ne',
        Real.log_div hc_pos_real.ne' hn_pos.ne', Real.log_div hc1_pos.ne' hc_pos_real.ne',
        Nat.cast_add, Nat.cast_one]
      have := hn_pos.ne'
      have := log_two_pos.ne'
      field_simp
      ring
    have hA_le_zero : A ≤ 0 :=
      Real.log_nonpos (div_nonneg hc1_pos.le hn_pos.le) ((div_le_one hn_pos).mpr hc1_le_n)
    have hA_ge : - Real.log (n : ℝ) ≤ A := by
      dsimp [A]
      rw [← Real.log_inv, inv_eq_one_div]
      exact Real.log_le_log (div_pos zero_lt_one hn_pos)
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ c + 1)) hn_pos.le)
    have hB_nn : 0 ≤ B := by
      dsimp [B]
      refine mul_nonneg hc_pos_real.le (Real.log_nonneg ?_)
      rw [one_le_div hc_pos_real, Nat.cast_add, Nat.cast_one]
      linarith
    have hB_le : B ≤ Real.log (n : ℝ) := by
      rcases eq_or_lt_of_le hn with rfl | hn3
      · have hc_eq1 : c = 1 := by omega
        subst hc_eq1
        dsimp [B]
        norm_num
      · have hB_le_one : B ≤ 1 := by
          dsimp [B]
          have hlog1 := Real.log_le_sub_one_of_pos (div_pos hc1_pos hc_pos_real)
          have hmul := mul_le_mul_of_nonneg_left hlog1 hc_pos_real.le
          have hsimp : (c : ℝ) * (((c + 1 : ℕ) : ℝ) / (c : ℝ) - 1) = 1 := by
            rw [Nat.cast_add, Nat.cast_one]
            have := hc_pos_real.ne'
            field_simp
            ring
          linarith
        have hone_le_logn : 1 ≤ Real.log (n : ℝ) := by
          rw [← Real.exp_le_exp]
          have hexp1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
          have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          rw [Real.exp_log hn_pos]
          exact hexp1.trans h3n
        exact hB_le_one.trans hone_le_logn
    have habs_AB : |A + B| ≤ Real.log (n : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hident, abs_div, abs_of_pos (mul_pos hn_pos log_two_pos), Real.logb, div_div,
      mul_comm (Real.log 2) (n : ℝ)]
    exact div_le_div_of_nonneg_right habs_AB (mul_pos hn_pos log_two_pos).le

/-- Updating one coordinate `i : Fin n` of a sample sequence changes `occurrenceNumber x`:
`N(x | update z i b) = N(x | z) - 1_{z i = x} + 1_{b = x}`. -/
private lemma occurrenceNumber_update_eq [DecidableEq Z] {n : ℕ} (z : Fin n → Z) (i : Fin n)
    (b x : Z) :
    (occurrenceNumber x (Function.update z i b) : ℝ) =
      (occurrenceNumber x z : ℝ) - (if z i = x then 1 else 0) + (if b = x then 1 else 0) := by
  classical
  simp_rw [occurrenceNumber_eq_sum_ite, Nat.cast_sum]
  rw [← Finset.sum_erase_add Finset.univ
      (fun j : Fin n ↦ ((if Function.update z i b j = x then 1 else 0 : ℕ) : ℝ))
      (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ
      (fun j : Fin n ↦ ((if z j = x then 1 else 0 : ℕ) : ℝ))
      (Finset.mem_univ i)]
  have herase :
      (∑ j ∈ Finset.univ.erase i,
        ((if Function.update z i b j = x then 1 else 0 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.univ.erase i, ((if z j = x then 1 else 0 : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, Function.update_self]
  split_ifs <;> norm_num

/-- **Coordinatewise bounded-differences bound for the Miller–Madow entropy estimator**:
when `2 ≤ n` and two sample sequences `z, z' : Fin n → Z` agree outside a single coordinate
`i : Fin n`,
$$\bigl|\hat{H}_{\mathrm{MM}}(z, l) - \hat{H}_{\mathrm{MM}}(z', l)\bigr| \le
  \frac{2 \log_2 n}{n}.$$ -/
theorem abs_millerMadowEntropy_sub_le [Fintype Z] [DecidableEq Z] {n : ℕ} (hn : 2 ≤ n)
    (l : ℕ) (i : Fin n) (z z' : Fin n → Z) (hzz' : ∀ j : Fin n, j ≠ i → z j = z' j) :
    |millerMadowEntropy z l - millerMadowEntropy z' l| ≤
      2 * Real.logb 2 (n : ℝ) / (n : ℝ) := by
  have hz' : z' = Function.update z i (z' i) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, hzz' j hji]
  let φ : ℕ → ℝ := fun c ↦ ((c : ℝ) / (n : ℝ)) * Real.logb 2 ((c : ℝ) / (n : ℝ))
  have hdiff :
      millerMadowEntropy z l - millerMadowEntropy z' l =
        ∑ x : Z, (φ (occurrenceNumber x z') - φ (occurrenceNumber x z)) := by
    rw [millerMadowEntropy_eq_neg_sum_univ_add, millerMadowEntropy_eq_neg_sum_univ_add]
    have hcancel :
        (- ∑ x : Z, φ (occurrenceNumber x z)) +
          ((l : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) -
        ((- ∑ x : Z, φ (occurrenceNumber x z')) +
          ((l : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1)) =
        (∑ x : Z, φ (occurrenceNumber x z')) - (∑ x : Z, φ (occurrenceNumber x z)) := by ring
    rw [hcancel, ← Finset.sum_sub_distrib]
  rw [hdiff]
  set a : Z := z i
  set b : Z := z' i
  by_cases hab : a = b
  · have hzeq : z' = z := by
      rw [hz', ← hab, Function.update_eq_self]
    rw [hzeq]
    simp only [sub_self, Finset.sum_const_zero, abs_zero]
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact div_nonneg (mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) hn_gt1.le))
      (by positivity)
  · have hcount_other : ∀ x : Z, x ≠ a → x ≠ b →
        occurrenceNumber x z' = occurrenceNumber x z := fun x hxa hxb ↦ by
      have h := occurrenceNumber_update_eq z i b x
      rw [← hz'] at h
      have h1 : z i ≠ x := Ne.symm hxa
      have h2 : b ≠ x := Ne.symm hxb
      simp only [h1, h2, ↓reduceIte, sub_zero, add_zero] at h
      exact_mod_cast h
    have hcount_a : occurrenceNumber a z = occurrenceNumber a z' + 1 := by
      have h := occurrenceNumber_update_eq z i b a
      rw [← hz'] at h
      have h1 : z i = a := rfl
      have h2 : b ≠ a := Ne.symm hab
      simp only [h1, h2, ↓reduceIte, add_zero] at h
      have h' : (occurrenceNumber a z : ℝ) = ((occurrenceNumber a z' + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h'
    have hcount_b : occurrenceNumber b z' = occurrenceNumber b z + 1 := by
      have h := occurrenceNumber_update_eq z i b b
      rw [← hz'] at h
      have h1 : z i ≠ b := hab
      simp only [h1, ↓reduceIte, sub_zero] at h
      have h' : (occurrenceNumber b z' : ℝ) = ((occurrenceNumber b z + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h'
    have hsum_two :
        (∑ x : Z, (φ (occurrenceNumber x z') - φ (occurrenceNumber x z))) =
          (φ (occurrenceNumber a z') - φ (occurrenceNumber a z)) +
            (φ (occurrenceNumber b z') - φ (occurrenceNumber b z)) := by
      rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _) (fun x _ hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [hcount_other x hx.1 hx.2, sub_self]),
        Finset.sum_pair hab]
    rw [hsum_two, hcount_a, hcount_b]
    have ha_lt : occurrenceNumber a z' < n := by
      have := occurrenceNumber_le a z
      omega
    have hb_lt : occurrenceNumber b z < n := by
      have := occurrenceNumber_le b z'
      omega
    have hstep_a := abs_div_mul_logb_succ_sub_le hn ha_lt
    have hstep_b := abs_div_mul_logb_succ_sub_le hn hb_lt
    calc
      |(φ (occurrenceNumber a z') - φ (occurrenceNumber a z' + 1)) +
          (φ (occurrenceNumber b z + 1) - φ (occurrenceNumber b z))|
        ≤ |φ (occurrenceNumber a z') - φ (occurrenceNumber a z' + 1)| +
            |φ (occurrenceNumber b z + 1) - φ (occurrenceNumber b z)| := abs_add_le _ _
      _ = |φ (occurrenceNumber a z' + 1) - φ (occurrenceNumber a z')| +
            |φ (occurrenceNumber b z + 1) - φ (occurrenceNumber b z)| := by rw [abs_sub_comm]
      _ ≤ Real.logb 2 (n : ℝ) / (n : ℝ) + Real.logb 2 (n : ℝ) / (n : ℝ) :=
          add_le_add hstep_a hstep_b
      _ = 2 * Real.logb 2 (n : ℝ) / (n : ℝ) := by ring

/-- **McDiarmid concentration bound for the Miller–Madow entropy estimator around its mean**:
for every `q : PMF Z`, `2 ≤ n`, and `0 < δ < 1`,
$$\Pr\left(\bigl|\hat{H}_{\mathrm{MM}}(Z^n, |Z|) - \mathbb{E}[\hat{H}_{\mathrm{MM}}(Z^n, |Z|)]\bigr|
  \le \log_2 n \sqrt{\frac{2}{n} \ln \frac{2}{\delta}}\right) \ge 1 - \delta.$$ -/
theorem one_sub_le_prob_abs_millerMadowEntropy_sub_expectation_le
    [Fintype Z] [DecidableEq Z] (q : PMF Z) {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ₁ : 0 < δ) (hδ₂ : δ < 1) :
    1 - δ ≤ ((PMF.pi fun _ : Fin n ↦ q).toOuterMeasure
      {z : Fin n → Z |
        |millerMadowEntropy z (Fintype.card Z) -
          ∑ z' : Fin n → Z,
            ((PMF.pi fun _ : Fin n ↦ q) z').toReal *
              millerMadowEntropy z' (Fintype.card Z)| ≤
          Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (2 / δ))}).toReal := by
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  let Q : PMF (Fin n → Z) := PMF.pi fun _ : Fin n ↦ q
  set μ : Measure (Fin n → Z) := Measure.pi fun _ : Fin n ↦ q.toMeasure
  have _ : IsProbabilityMeasure μ := inferInstance
  let f : (Fin n → Z) → ℝ := fun z ↦ millerMadowEntropy z (Fintype.card Z)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hInt :
      (∑ z' : Fin n → Z, (Q z').toReal * f z') = ∫ z', f z' ∂μ := by
    dsimp [μ]
    rw [← toMeasure_pmf_pi_eq_measure_pi, Q.integral_eq_sum]
    simp [smul_eq_mul]
  set c : ℝ := 2 * Real.logb 2 (n : ℝ) / (n : ℝ)
  set r : ℝ := Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (2 / δ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlogbn_pos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) hn_gt1
  have hc_pos : 0 < c := div_pos (mul_pos (by norm_num) hlogbn_pos) hn_pos
  have h2divδ_gt1 : 1 < 2 / δ := (one_lt_div hδ₁).mpr (by linarith)
  have hlog_2divδ_pos : 0 < Real.log (2 / δ) := Real.log_pos h2divδ_gt1
  have hrad_nn : 0 ≤ (2 / (n : ℝ)) * Real.log (2 / δ) :=
    mul_nonneg (div_nonneg (by norm_num) hn_pos.le) hlog_2divδ_pos.le
  have hr_nn : 0 ≤ r := mul_nonneg hlogbn_pos.le (Real.sqrt_nonneg _)
  have hbd : ∀ (i : Fin n) (z z' : Fin n → Z),
      (∀ j, j ≠ i → z j = z' j) → |f z - f z'| ≤ c :=
    fun i z z' hzz' ↦ abs_millerMadowEntropy_sub_le hn (Fintype.card Z) i z z' hzz'
  have hsubg := TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
    (fun _ : Fin n ↦ q.toMeasure) f hf_meas (fun _ : Fin n ↦ c) hbd
  let E : Set (Fin n → Z) := {z : Fin n → Z | |f z - ∫ z', f z' ∂μ| ≤ r}
  rw [hInt, toReal_toOuterMeasure_pmf_pi_eq_measureReal_pi (fun _ : Fin n ↦ q) E]
  have hE_meas : MeasurableSet E := E.toFinite.measurableSet
  have hcompl_eq : μ.real Eᶜ = 1 - μ.real E := by
    linarith [probReal_add_probReal_compl (μ := μ) hE_meas]
  have hcompl_sub : Eᶜ ⊆ {z : Fin n → Z | r ≤ |f z - ∫ z', f z' ∂μ|} := by
    intro z hz
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
    exact hz.le
  have htail₁ := hsubg.measure_ge_le hr_nn
  have htail₂ := hsubg.neg.measure_ge_le hr_nn
  have hexp_eq :
      Real.exp (-r ^ 2 / (2 * ((∑ _i : Fin n, c.toNNReal ^ 2 / 4 : ℝ≥0) : ℝ))) = δ / 2 := by
    have harg :
        -r ^ 2 / (2 * ((∑ _i : Fin n, c.toNNReal ^ 2 / 4 : ℝ≥0) : ℝ)) =
          -Real.log (2 / δ) := by
      rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four (c := fun _ : Fin n ↦ c)
        (fun _ ↦ hc_pos.le), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [r, c]
      rw [mul_pow, Real.sq_sqrt hrad_nn]
      have := hn_pos.ne'
      have := hlogbn_pos.ne'
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ₁), inv_div]
  have hcompl_le : μ.real Eᶜ ≤ δ := by
    calc
      μ.real Eᶜ ≤ μ.real {z : Fin n → Z | r ≤ |f z - ∫ z', f z' ∂μ|} :=
        measureReal_mono hcompl_sub (measure_ne_top μ _)
      _ ≤ μ.real {z : Fin n → Z | r ≤ f z - ∫ z', f z' ∂μ} +
            μ.real {z : Fin n → Z | r ≤ -(f z - ∫ z', f z' ∂μ)} :=
        TauCeti.measureReal_le_abs_le_add (f := fun z ↦ f z - ∫ z', f z' ∂μ)
      _ ≤ Real.exp (-r ^ 2 / (2 * ((∑ _i : Fin n, c.toNNReal ^ 2 / 4 : ℝ≥0) : ℝ))) +
            Real.exp (-r ^ 2 / (2 * ((∑ _i : Fin n, c.toNNReal ^ 2 / 4 : ℝ≥0) : ℝ))) :=
        add_le_add htail₁ htail₂
      _ = δ / 2 + δ / 2 := by rw [hexp_eq]
      _ = δ := by ring
  linarith

/-- **High-probability estimation error bound for the Miller–Madow corrected entropy estimator**:
if $Z_1, \dots, Z_n$ are i.i.d. random variables drawn from a PMF `q : PMF Z` on a finite alphabet
`Z`, $n \ge 2$, and $0 < \delta < 1$, then with probability at least $1 - \delta$,
$$\bigl|\hat{H}_{\mathrm{MM}}(Z^n, |Z|) - H_2(q)\bigr| \le
  \frac{|Z| - 1}{2 n} \log_2 e +
  \log_2 n \sqrt{\frac{2}{n} \ln \frac{2}{\delta}}.$$ -/
theorem one_sub_le_prob_abs_millerMadowEntropy_sub_le
    [Fintype Z] [DecidableEq Z] (q : PMF Z) {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ₁ : 0 < δ) (hδ₂ : δ < 1) :
    1 - δ ≤ ((PMF.pi fun _ : Fin n ↦ q).toOuterMeasure
      {z : Fin n → Z |
        |millerMadowEntropy z (Fintype.card Z) - pmfEntropyBase 2 q| ≤
          ((Fintype.card Z : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) +
            Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (2 / δ))}).toReal := by
  have hn_pos : 0 < n := by omega
  have hbias := abs_expectation_millerMadowEntropy_sub_pmfEntropyBase_le q hn_pos
  have hdev := one_sub_le_prob_abs_millerMadowEntropy_sub_expectation_le q hn hδ₁ hδ₂
  let _ : MeasurableSpace Z := ⊤
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have hne_top :
      (PMF.pi fun _ : Fin n ↦ q).toOuterMeasure
        {z : Fin n → Z |
          |millerMadowEntropy z (Fintype.card Z) - pmfEntropyBase 2 q| ≤
            ((Fintype.card Z : ℝ) - 1) / (2 * (n : ℝ)) * Real.logb 2 (Real.exp 1) +
              Real.logb 2 (n : ℝ) * Real.sqrt ((2 / (n : ℝ)) * Real.log (2 / δ))} ≠ ⊤ := by
    rw [← (PMF.pi fun _ : Fin n ↦ q).toMeasure_apply_eq_toOuterMeasure]
    exact measure_ne_top _ _
  refine hdev.trans (ENNReal.toReal_mono hne_top
    ((PMF.pi fun _ : Fin n ↦ q).toOuterMeasure.mono fun z hz ↦ ?_))
  rw [Set.mem_ofPred_eq] at hz ⊢
  have htri := abs_sub_le (millerMadowEntropy z (Fintype.card Z))
    (∑ z' : Fin n → Z,
      ((PMF.pi fun _ : Fin n ↦ q) z').toReal * millerMadowEntropy z' (Fintype.card Z))
    (pmfEntropyBase 2 q)
  linarith

end MillerMadowErrorBound

end Papers.arxiv_2401_13202

end
