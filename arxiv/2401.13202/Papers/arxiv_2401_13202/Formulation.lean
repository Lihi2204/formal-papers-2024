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

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Formulation, Mismatched Decoding Metrics, and LM Rate Bounds

Formalization of the notation, communication model, mismatched decoding metrics, and LM rate
variational formulation and bounds from Sections I, II, V, and Appendix A of Jiakun Liu, Wenyi
Zhang, and H. Vincent Poor, *PAC Learnability for Reliable Communication over Discrete Memoryless
Channels* (`arXiv:2401.13202v1`).

Specifically, this module develops:
- Symbol occurrence counts `occurrenceNumber` (`N(x | \mathbf{x})`) in finite sequences, together
  with total-sum conservation, support characterizations, and marginalization identities on product
  alphabets.
- Block codebook rates `codebookRate`, non-negative decoding metrics `IsDecodingMetric`
  (`k : X × Y → [0, ∞)`), per-codeword product decoding scores `codewordMetricProd`, metric decoding
  optimality `IsMetricDecodedMessage`, the maximum-likelihood decoding metric `mlDecodingMetric`,
  and matched/mismatched metric predicates `IsMatchedMetric` and `IsMismatchedMetric`.
- The extended-real expected base-$2$ log-metric `expectedLogMetric` (taking value `⊥ = -∞` whenever
  a zero or non-positive metric value occurs on the positive-probability support of `p × w`), the
  auxiliary channel constraint set `lmConstraintSet` (`\tilde{W}(p, w)`), and the LM rate
  `lmRate p w k` (`I_{\mathrm{LM}}(p, w, k)`), together with attainment of the minimum
  `isLeast_image_channelMutualInfo_lmConstraintSet`, `0 ≤ lmRate p w k ≤ channelMutualInfo p w`,
  and `lmRate p w (mlDecodingMetric w) = channelMutualInfo p w`.
- The zero-LM-rate condition `lmRate_eq_zero_of_pos_of_eq_zero` showing that if
  `p(a) w(b | a) > 0` and `k(a, b) = 0`, then `lmRate p w k = 0`.
- The `(θ, a)` dual lower bound `sum_logb_rpow_mul_rpow_div_le_lmRate`, its support-restricted
  specialization `sum_logb_div_mul_sum_support_le_lmRate`, and the sufficient condition
  `channelMutualInfo_sub_lt_lmRate` guaranteeing `channelMutualInfo p w - ε < lmRate p w k`.

## Main declarations

- `Papers.«arxiv-2401.13202».occurrenceNumber`,
  `Papers.«arxiv-2401.13202».sum_occurrenceNumber_eq`,
  `Papers.«arxiv-2401.13202».sum_occurrenceNumber_fst`,
  `Papers.«arxiv-2401.13202».sum_occurrenceNumber_snd`.
- `Papers.«arxiv-2401.13202».codebookRate`, `Papers.«arxiv-2401.13202».IsDecodingMetric`,
  `Papers.«arxiv-2401.13202».codewordMetricProd`,
  `Papers.«arxiv-2401.13202».codewordMetricProd_eq_zero_of_exists`,
  `Papers.«arxiv-2401.13202».IsMetricDecodedMessage`,
  `Papers.«arxiv-2401.13202».mlDecodingMetric`, `Papers.«arxiv-2401.13202».IsMatchedMetric`,
  `Papers.«arxiv-2401.13202».IsMismatchedMetric`.
- `Papers.«arxiv-2401.13202».expectedLogMetric`, `Papers.«arxiv-2401.13202».lmConstraintSet`,
  `Papers.«arxiv-2401.13202».lmRate`,
  `Papers.«arxiv-2401.13202».isLeast_image_channelMutualInfo_lmConstraintSet`,
  `Papers.«arxiv-2401.13202».exists_mem_lmConstraintSet_channelMutualInfo_eq_lmRate`,
  `Papers.«arxiv-2401.13202».lmRate_nonneg`,
  `Papers.«arxiv-2401.13202».lmRate_le_channelMutualInfo`,
  `Papers.«arxiv-2401.13202».lmRate_mlDecodingMetric`.
- `Papers.«arxiv-2401.13202».lmRate_eq_zero_of_pos_of_eq_zero`.
- `Papers.«arxiv-2401.13202».sum_logb_rpow_mul_rpow_div_le_lmRate`,
  `Papers.«arxiv-2401.13202».sum_logb_div_mul_sum_support_le_lmRate`,
  `Papers.«arxiv-2401.13202».sum_logb_div_mul_sum_le_lmRate`,
  `Papers.«arxiv-2401.13202».channelMutualInfo_sub_lt_lmRate`.

## Source correspondence

In `arXiv:2401.13202v1`:
- `subsections/introduction-notation.tex` (`\label{u:introduction.notation}`):
  `occurrenceNumber`, `occurrenceNumber_def`, `occurrenceNumber_eq_sum_ite`,
  `occurrenceNumber_le`, `sum_occurrenceNumber_eq`, `occurrenceNumber_pos_iff`,
  `occurrenceNumber_eq_zero_iff`, `sum_occurrenceNumber_fst`, `sum_occurrenceNumber_snd`.
- `subsections/introduction-model.tex` (`\label{u:introduction.model}`):
  `codebookRate`, `codebookRate_def`, `IsDecodingMetric`, `isDecodingMetric_def`,
  `isDecodingMetric_iff`, `codewordMetricProd`, `codewordMetricProd_def`,
  `codewordMetricProd_nonneg`, `codewordMetricProd_eq_zero_of_exists`, `IsMetricDecodedMessage`,
  `isMetricDecodedMessage_def`, `isMetricDecodedMessage_iff`, `mlDecodingMetric`,
  `mlDecodingMetric_def`, `mlDecodingMetric_apply`, `isDecodingMetric_mlDecodingMetric`,
  `IsMatchedMetric`, `isMatchedMetric_def`, `isMatchedMetric_iff`,
  `isMatchedMetric_mlDecodingMetric`, `IsMismatchedMetric`, `isMismatchedMetric_def`,
  `isMismatchedMetric_iff`, `isMismatchedMetric_iff_not_isMatchedMetric`.
- `sections/formulation.tex` (`\label{s:formulation}`, `\label{e:formulation.lmrate}`,
  `\label{e:formulation.means}`):
  `expectedLogMetric`, `expectedLogMetric_def`, `expectedLogMetric_eq_bot_iff`,
  `expectedLogMetric_ne_bot_iff`, `expectedLogMetric_eq_bot_iff_of_isDecodingMetric`,
  `expectedLogMetric_eq_bot_of_pos_of_eq_zero`, `expectedLogMetric_eq_coe_of_pos`,
  `lmConstraintSet`, `lmConstraintSet_def`, `mem_lmConstraintSet_iff`,
  `self_mem_lmConstraintSet`, `lmConstraintSet_nonempty`, `lmRate`, `lmRate_def`,
  `bddBelow_image_channelMutualInfo_lmConstraintSet`, `lmRate_le_of_mem_lmConstraintSet`,
  `le_lmRate_iff`, `isLeast_image_channelMutualInfo_lmConstraintSet`,
  `exists_mem_lmConstraintSet_channelMutualInfo_eq_lmRate`, `lmRate_nonneg`,
  `lmRate_le_channelMutualInfo`, `lmRate_mlDecodingMetric`.
- `sections/sketch.tex` (`\label{lem:sketch.c0lmr}`) and `subsections/lemmaproofs-c0lmr.tex`
  (`\label{u:lemmaproofs.c0lmr}`):
  `channelOutputPMF_const`, `channelMutualInfo_const`, `lmRate_eq_zero_of_pos_of_eq_zero`.
- `sections/sketch.tex` (`\label{lem:sketch.chlmr}`, `\label{e:sketch.chlmr}`) and
  `subsections/lemmaproofs-chlmr.tex` (`\label{u:lemmaproofs.chlmr}`,
  `\label{e:lemmaproofs.chlmr.logarithms}`):
  `sum_logb_rpow_mul_rpow_div_le_lmRate`, `sum_logb_div_mul_sum_support_le_lmRate`,
  `sum_logb_div_mul_sum_le_lmRate`, `channelMutualInfo_sub_lt_lmRate`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_13202

open scoped BigOperators ENNReal NNReal
open InformationTheory Set

/-! ### Symbol occurrence counts in finite sequences -/

section OccurrenceNumber

variable {α X Y : Type*} {n : ℕ}

/-- Number of occurrences $N(x \mid \mathbf{s}) = |\{i \in \mathrm{Fin}\,n : s_i = x\}|$ of a symbol
`x : α` in a finite sequence `s : Fin n → α`. -/
def occurrenceNumber [DecidableEq α] (x : α) (s : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ s i = x).card

/-- Definitional unfolding of `occurrenceNumber`. -/
lemma occurrenceNumber_def [DecidableEq α] (x : α) (s : Fin n → α) :
    occurrenceNumber x s = (Finset.univ.filter fun i : Fin n ↦ s i = x).card := rfl

/-- Indicator-sum representation of `occurrenceNumber x s`. -/
theorem occurrenceNumber_eq_sum_ite [DecidableEq α] (x : α) (s : Fin n → α) :
    occurrenceNumber x s = ∑ i : Fin n, if s i = x then 1 else 0 := by
  rw [occurrenceNumber_def, Finset.card_filter]

/-- The occurrence count `occurrenceNumber x s` of any symbol in a sequence of length `n` is at
most `n`. -/
@[simp]
theorem occurrenceNumber_le [DecidableEq α] (x : α) (s : Fin n → α) :
    occurrenceNumber x s ≤ n := by
  simpa [occurrenceNumber_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦ s i = x)

/-- Summing `occurrenceNumber x s` over all `x : α` in a finite alphabet yields the sequence length
`n`. -/
theorem sum_occurrenceNumber_eq [DecidableEq α] [Fintype α] (s : Fin n → α) :
    ∑ x : α, occurrenceNumber x s = n := by
  simp_rw [occurrenceNumber_eq_sum_ite]
  rw [Finset.sum_comm]
  simp

/-- A symbol `x` has positive occurrence count in `s` if and only if `s i = x` for some index
`i`. -/
theorem occurrenceNumber_pos_iff [DecidableEq α] {x : α} {s : Fin n → α} :
    0 < occurrenceNumber x s ↔ ∃ i : Fin n, s i = x := by
  simp [occurrenceNumber_def, Finset.card_pos, Finset.Nonempty]

/-- A symbol `x` has zero occurrence count in `s` if and only if `s i ≠ x` for every index `i`. -/
theorem occurrenceNumber_eq_zero_iff [DecidableEq α] {x : α} {s : Fin n → α} :
    occurrenceNumber x s = 0 ↔ ∀ i : Fin n, s i ≠ x := by
  simp [occurrenceNumber_def, Finset.filter_eq_empty_iff]

/-- Marginalizing pair occurrence counts `occurrenceNumber (x, y) s` over the second coordinate
`y : Y` recovers the first-coordinate occurrence count `occurrenceNumber x (fun i ↦ (s i).1)`. -/
theorem sum_occurrenceNumber_fst [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (s : Fin n → X × Y) (x : X) :
    ∑ y : Y, occurrenceNumber (x, y) s = occurrenceNumber x (fun i ↦ (s i).1) := by
  simp_rw [occurrenceNumber_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpair : ∀ y : Y, (s i = (x, y)) ↔ ((s i).1 = x ∧ (s i).2 = y) :=
    fun y ↦ Prod.ext_iff
  simp_rw [hpair]
  by_cases hx : (s i).1 = x <;> simp [hx]

/-- Marginalizing pair occurrence counts `occurrenceNumber (x, y) s` over the first coordinate
`x : X` recovers the second-coordinate occurrence count `occurrenceNumber y (fun i ↦ (s i).2)`. -/
theorem sum_occurrenceNumber_snd [DecidableEq X] [DecidableEq Y] [Fintype X]
    (s : Fin n → X × Y) (y : Y) :
    ∑ x : X, occurrenceNumber (x, y) s = occurrenceNumber y (fun i ↦ (s i).2) := by
  simp_rw [occurrenceNumber_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpair : ∀ x : X, (s i = (x, y)) ↔ ((s i).1 = x ∧ (s i).2 = y) :=
    fun x ↦ Prod.ext_iff
  simp_rw [hpair]
  by_cases hy : (s i).2 = y <;> simp [hy]

end OccurrenceNumber

/-! ### Communication model, codebook rate, and mismatched decoding metrics -/

section CommunicationModel

variable {X Y : Type*} {M T : ℕ}

/-- Code rate $\log_2(M) / T$ (in bits per channel use) of a codebook with `M` codewords of length
`T`. -/
def codebookRate (M T : ℕ) : ℝ :=
  Real.logb 2 (M : ℝ) / (T : ℝ)

/-- Definitional unfolding of `codebookRate`. -/
lemma codebookRate_def (M T : ℕ) :
    codebookRate M T = Real.logb 2 (M : ℝ) / (T : ℝ) := rfl

/-- A function `k : X × Y → ℝ` is a decoding metric (`k : X × Y → [0, ∞)`) if `0 ≤ k (x, y)` for
all `x : X` and `y : Y`. -/
def IsDecodingMetric (k : X × Y → ℝ) : Prop :=
  ∀ x y, 0 ≤ k (x, y)

/-- Definitional unfolding of `IsDecodingMetric`. -/
lemma isDecodingMetric_def (k : X × Y → ℝ) :
    IsDecodingMetric k = (∀ x y, 0 ≤ k (x, y)) := rfl

/-- Pointwise nonnegativity characterization of `IsDecodingMetric`. -/
@[simp, grind =]
theorem isDecodingMetric_iff {k : X × Y → ℝ} :
    IsDecodingMetric k ↔ ∀ x y, 0 ≤ k (x, y) := Iff.rfl

/-- For a decoding metric `k`, `k (x, y) ≤ 0` is equivalent to `k (x, y) = 0`. -/
theorem IsDecodingMetric.nonpos_iff_eq_zero {k : X × Y → ℝ} (hk : IsDecodingMetric k)
    (x : X) (y : Y) : k (x, y) ≤ 0 ↔ k (x, y) = 0 :=
  ⟨fun h ↦ le_antisymm h (hk x y), le_of_eq⟩

/-- For a decoding metric `k`, `0 < k (x, y)` is equivalent to `k (x, y) ≠ 0`. -/
theorem IsDecodingMetric.pos_iff_ne_zero {k : X × Y → ℝ} (hk : IsDecodingMetric k)
    (x : X) (y : Y) : 0 < k (x, y) ↔ k (x, y) ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (hk x y) (Ne.symm h)⟩

/-- Product decoding metric score $\prod_{t = 1}^T k(x_t, y_t)$ assigned by a decoding metric
`k : X × Y → ℝ` to an input codeword `x : Fin T → X` and an output word `y : Fin T → Y`. -/
def codewordMetricProd (k : X × Y → ℝ) (x : Fin T → X) (y : Fin T → Y) : ℝ :=
  ∏ t : Fin T, k (x t, y t)

/-- Definitional unfolding of `codewordMetricProd`. -/
lemma codewordMetricProd_def (k : X × Y → ℝ) (x : Fin T → X) (y : Fin T → Y) :
    codewordMetricProd k x y = ∏ t : Fin T, k (x t, y t) := rfl

/-- When `k` is a decoding metric, `codewordMetricProd k x y` is nonnegative. -/
theorem codewordMetricProd_nonneg {k : X × Y → ℝ} (hk : IsDecodingMetric k)
    (x : Fin T → X) (y : Fin T → Y) : 0 ≤ codewordMetricProd k x y :=
  Finset.prod_nonneg fun t _ ↦ hk (x t) (y t)

/-- If a codeword `x` and output sequence `y` visit a pair `(a, b)` at some time `t : Fin T` where
`k (a, b) = 0`, then their product decoding metric score `codewordMetricProd k x y` vanishes. -/
theorem codewordMetricProd_eq_zero_of_exists (k : X × Y → ℝ) (x : Fin T → X) (y : Fin T → Y)
    {a : X} {b : Y} (ht : ∃ t : Fin T, x t = a ∧ y t = b) (hk0 : k (a, b) = 0) :
    codewordMetricProd k x y = 0 := by
  rcases ht with ⟨t, hxt, hyt⟩
  rw [codewordMetricProd_def]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hxt, hyt, hk0])

/-- Message `mHat : Fin M` is selected by the metric decoder with codebook
`codebook : Fin M → Fin T → X` and decoding metric `k : X × Y → ℝ` on received output
`y : Fin T → Y` if `mHat` maximizes `codewordMetricProd k (codebook m) y` over all `m : Fin M`. -/
def IsMetricDecodedMessage (codebook : Fin M → Fin T → X) (k : X × Y → ℝ)
    (y : Fin T → Y) (mHat : Fin M) : Prop :=
  ∀ m : Fin M, codewordMetricProd k (codebook m) y ≤ codewordMetricProd k (codebook mHat) y

/-- Definitional unfolding of `IsMetricDecodedMessage`. -/
lemma isMetricDecodedMessage_def (codebook : Fin M → Fin T → X) (k : X × Y → ℝ)
    (y : Fin T → Y) (mHat : Fin M) :
    IsMetricDecodedMessage codebook k y mHat =
      (∀ m : Fin M,
        codewordMetricProd k (codebook m) y ≤ codewordMetricProd k (codebook mHat) y) := rfl

/-- Characterization of `IsMetricDecodedMessage`. -/
@[simp, grind =]
theorem isMetricDecodedMessage_iff {codebook : Fin M → Fin T → X} {k : X × Y → ℝ}
    {y : Fin T → Y} {mHat : Fin M} :
    IsMetricDecodedMessage codebook k y mHat ↔
      ∀ m : Fin M,
        codewordMetricProd k (codebook m) y ≤ codewordMetricProd k (codebook mHat) y := Iff.rfl

/-- Maximum-likelihood decoding metric $k_{\mathrm{ML}}(x, y) = w(y \mid x)$ associated with a
discrete memoryless channel `w : DiscreteChannel X Y`. -/
def mlDecodingMetric (w : DiscreteChannel X Y) : X × Y → ℝ :=
  fun z ↦ (w z.1 z.2).toReal

/-- Definitional unfolding of `mlDecodingMetric`. -/
lemma mlDecodingMetric_def (w : DiscreteChannel X Y) :
    mlDecodingMetric w = fun z ↦ (w z.1 z.2).toReal := rfl

/-- Pointwise evaluation of `mlDecodingMetric w` at `z : X × Y`. -/
@[simp, grind =]
theorem mlDecodingMetric_apply (w : DiscreteChannel X Y) (z : X × Y) :
    mlDecodingMetric w z = (w z.1 z.2).toReal := rfl

/-- The maximum-likelihood decoding metric `mlDecodingMetric w` is a valid decoding metric. -/
theorem isDecodingMetric_mlDecodingMetric (w : DiscreteChannel X Y) :
    IsDecodingMetric (mlDecodingMetric w) :=
  fun _ _ ↦ ENNReal.toReal_nonneg

/-- A decoding metric `k` is matched to the channel `w` if `k (x, y) = (w x y).toReal` for all
`x : X` and `y : Y`. -/
def IsMatchedMetric (w : DiscreteChannel X Y) (k : X × Y → ℝ) : Prop :=
  ∀ x y, k (x, y) = (w x y).toReal

/-- Definitional unfolding of `IsMatchedMetric`. -/
lemma isMatchedMetric_def (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    IsMatchedMetric w k = (∀ x y, k (x, y) = (w x y).toReal) := rfl

/-- Characterization of `IsMatchedMetric`. -/
@[simp, grind =]
theorem isMatchedMetric_iff {w : DiscreteChannel X Y} {k : X × Y → ℝ} :
    IsMatchedMetric w k ↔ ∀ x y, k (x, y) = (w x y).toReal := Iff.rfl

/-- `mlDecodingMetric w` is matched to `w`. -/
theorem isMatchedMetric_mlDecodingMetric (w : DiscreteChannel X Y) :
    IsMatchedMetric w (mlDecodingMetric w) :=
  fun _ _ ↦ rfl

/-- A decoding metric `k` is mismatched to the channel `w` if `k (x, y) ≠ (w x y).toReal` for some
`x : X` and `y : Y`. -/
def IsMismatchedMetric (w : DiscreteChannel X Y) (k : X × Y → ℝ) : Prop :=
  ∃ x y, k (x, y) ≠ (w x y).toReal

/-- Definitional unfolding of `IsMismatchedMetric`. -/
lemma isMismatchedMetric_def (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    IsMismatchedMetric w k = (∃ x y, k (x, y) ≠ (w x y).toReal) := rfl

/-- Characterization of `IsMismatchedMetric`. -/
@[simp, grind =]
theorem isMismatchedMetric_iff {w : DiscreteChannel X Y} {k : X × Y → ℝ} :
    IsMismatchedMetric w k ↔ ∃ x y, k (x, y) ≠ (w x y).toReal := Iff.rfl

/-- A decoding metric is mismatched to `w` if and only if it is not matched to `w`. -/
theorem isMismatchedMetric_iff_not_isMatchedMetric {w : DiscreteChannel X Y} {k : X × Y → ℝ} :
    IsMismatchedMetric w k ↔ ¬ IsMatchedMetric w k := by
  simp [IsMismatchedMetric, IsMatchedMetric]

end CommunicationModel

/-! ### Expected log-metric, auxiliary channel constraint set, and LM rate -/

section LMRate

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Extended-real expected base-$2$ log-metric
$\mathbb{E}_{(X, Y) \sim p \times w}[\log_2 k(X, Y)] \in [-\infty, \infty)$ under input distribution
`p : PMF X` and channel `w : DiscreteChannel X Y`. When `k (x, y) ≤ 0` for some pair `(x, y)` with
`0 < (p x).toReal * (w x y).toReal`, the expectation takes the value `⊥ = -∞`. -/
def expectedLogMetric (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) : EReal :=
  by
    classical
    exact if ∃ x : X, ∃ y : Y, 0 < (p x).toReal * (w x y).toReal ∧ k (x, y) ≤ 0 then ⊥
      else ((∑ x : X, ∑ y : Y,
        (p x).toReal * (w x y).toReal * Real.logb 2 (k (x, y)) : ℝ) : EReal)

/-- Definitional unfolding of `expectedLogMetric`. -/
lemma expectedLogMetric_def (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    expectedLogMetric p w k =
      by
        classical
        exact if ∃ x : X, ∃ y : Y, 0 < (p x).toReal * (w x y).toReal ∧ k (x, y) ≤ 0 then ⊥
          else ((∑ x : X, ∑ y : Y,
            (p x).toReal * (w x y).toReal * Real.logb 2 (k (x, y)) : ℝ) : EReal) := rfl

/-- `expectedLogMetric p w k` equals `⊥` if and only if `k (x, y) ≤ 0` at some positive-probability
pair `(x, y)` of `p × w`. -/
theorem expectedLogMetric_eq_bot_iff (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    expectedLogMetric p w k = ⊥ ↔
      ∃ x : X, ∃ y : Y, 0 < (p x).toReal * (w x y).toReal ∧ k (x, y) ≤ 0 := by
  classical
  rw [expectedLogMetric_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (EReal.coe_ne_bot _) h

/-- `expectedLogMetric p w k` is not `⊥` if and only if `0 < k (x, y)` for every pair `(x, y)` in
the positive-probability support of `p × w`. -/
theorem expectedLogMetric_ne_bot_iff (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    expectedLogMetric p w k ≠ ⊥ ↔
      ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal → 0 < k (x, y) := by
  rw [ne_eq, expectedLogMetric_eq_bot_iff]
  push Not
  rfl

/-- For a decoding metric `k`, `expectedLogMetric p w k = ⊥` if and only if `k (x, y) = 0` at some
pair `(x, y)` with `0 < (p x).toReal * (w x y).toReal`. -/
theorem expectedLogMetric_eq_bot_iff_of_isDecodingMetric (p : PMF X) (w : DiscreteChannel X Y)
    {k : X × Y → ℝ} (hk : IsDecodingMetric k) :
    expectedLogMetric p w k = ⊥ ↔
      ∃ x : X, ∃ y : Y, 0 < (p x).toReal * (w x y).toReal ∧ k (x, y) = 0 := by
  rw [expectedLogMetric_eq_bot_iff]
  exact exists_congr fun x ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ hk.nonpos_iff_eq_zero x y

/-- If `0 < (p a).toReal * (w a b).toReal` and `k (a, b) = 0`, then
`expectedLogMetric p w k = ⊥`. -/
theorem expectedLogMetric_eq_bot_of_pos_of_eq_zero {p : PMF X} {w : DiscreteChannel X Y}
    {k : X × Y → ℝ} {a : X} {b : Y} (hab : 0 < (p a).toReal * (w a b).toReal)
    (hk0 : k (a, b) = 0) : expectedLogMetric p w k = ⊥ :=
  (expectedLogMetric_eq_bot_iff p w k).mpr ⟨a, b, hab, hk0.le⟩

/-- When `0 < k (x, y)` on the positive-probability support of `p × w`, `expectedLogMetric p w k`
is the coerced real expectation
`∑ x, ∑ y, (p x).toReal * (w x y).toReal * Real.logb 2 (k (x, y))`. -/
theorem expectedLogMetric_eq_coe_of_pos {p : PMF X} {w : DiscreteChannel X Y} {k : X × Y → ℝ}
    (hpos : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal → 0 < k (x, y)) :
    expectedLogMetric p w k =
      ((∑ x : X, ∑ y : Y,
        (p x).toReal * (w x y).toReal * Real.logb 2 (k (x, y)) : ℝ) : EReal) := by
  classical
  rw [expectedLogMetric_def]
  split_ifs with h
  · rcases h with ⟨x, y, hxy, hkxy⟩
    exact False.elim (not_lt_of_ge hkxy (hpos x y hxy))
  · rfl

/-- Auxiliary channel constraint set $\tilde{W}(p, w)$ consisting of all transition kernels
`wTilde : DiscreteChannel X Y` that preserve the output distribution
(`channelOutputPMF p wTilde = channelOutputPMF p w`) and do not decrease the expected log-metric
(`expectedLogMetric p w k ≤ expectedLogMetric p wTilde k`). -/
def lmConstraintSet (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    Set (DiscreteChannel X Y) :=
  {wTilde : DiscreteChannel X Y |
    channelOutputPMF p wTilde = channelOutputPMF p w ∧
      expectedLogMetric p w k ≤ expectedLogMetric p wTilde k}

/-- Definitional unfolding of `lmConstraintSet`. -/
lemma lmConstraintSet_def (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    lmConstraintSet p w k =
      {wTilde : DiscreteChannel X Y |
        channelOutputPMF p wTilde = channelOutputPMF p w ∧
          expectedLogMetric p w k ≤ expectedLogMetric p wTilde k} := rfl

/-- Membership characterization for `lmConstraintSet p w k`. -/
@[simp, grind =]
theorem mem_lmConstraintSet_iff {p : PMF X} {w : DiscreteChannel X Y} {k : X × Y → ℝ}
    {wTilde : DiscreteChannel X Y} :
    wTilde ∈ lmConstraintSet p w k ↔
      channelOutputPMF p wTilde = channelOutputPMF p w ∧
        expectedLogMetric p w k ≤ expectedLogMetric p wTilde k := Iff.rfl

/-- The true channel `w` always belongs to `lmConstraintSet p w k`. -/
theorem self_mem_lmConstraintSet (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    w ∈ lmConstraintSet p w k :=
  ⟨rfl, le_rfl⟩

/-- `lmConstraintSet p w k` is always nonempty. -/
theorem lmConstraintSet_nonempty (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    (lmConstraintSet p w k).Nonempty :=
  ⟨w, self_mem_lmConstraintSet p w k⟩

/-- When `0 < k (x, y)` on the support of `p × w`, any `wTilde ∈ lmConstraintSet p w k` also has
`0 < k (x, y)` on the support of `p × wTilde` and satisfies the real-valued expectation inequality
`∑ x, ∑ y, (p x).toReal * (w x y).toReal * log₂ k(x, y) ≤
∑ x, ∑ y, (p x).toReal * (wTilde x y).toReal * log₂ k(x, y)`. -/
theorem sum_expectedLogMetric_le_of_mem_lmConstraintSet {p : PMF X} {w wTilde : DiscreteChannel X Y}
    {k : X × Y → ℝ} (hw : wTilde ∈ lmConstraintSet p w k)
    (hpos : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal → 0 < k (x, y)) :
    (∀ (x : X) (y : Y), 0 < (p x).toReal * (wTilde x y).toReal → 0 < k (x, y)) ∧
      (∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal * Real.logb 2 (k (x, y))) ≤
        ∑ x : X, ∑ y : Y, (p x).toReal * (wTilde x y).toReal * Real.logb 2 (k (x, y)) := by
  have hw_ne_bot : expectedLogMetric p w k ≠ ⊥ :=
    (expectedLogMetric_ne_bot_iff p w k).mpr hpos
  have hwTilde_ne_bot : expectedLogMetric p wTilde k ≠ ⊥ :=
    fun hbot ↦ hw_ne_bot (le_bot_iff.mp (hbot ▸ hw.2))
  have hposTilde : ∀ (x : X) (y : Y), 0 < (p x).toReal * (wTilde x y).toReal → 0 < k (x, y) :=
    (expectedLogMetric_ne_bot_iff p wTilde k).mp hwTilde_ne_bot
  refine ⟨hposTilde, ?_⟩
  have hle := hw.2
  rw [expectedLogMetric_eq_coe_of_pos hpos, expectedLogMetric_eq_coe_of_pos hposTilde,
    EReal.coe_le_coe_iff] at hle
  exact hle

/-- The LM rate
$I_{\mathrm{LM}}(p, w, k) = \inf_{\tilde{w} \in \tilde{W}(p, w)} I(p, \tilde{w})$ of an input
distribution `p : PMF X`, discrete memoryless channel `w : DiscreteChannel X Y`, and decoding
metric `k : X × Y → ℝ`. -/
def lmRate (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) : ℝ :=
  sInf ((fun wTilde ↦ channelMutualInfo p wTilde) '' lmConstraintSet p w k)

/-- Definitional unfolding of `lmRate`. -/
lemma lmRate_def (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    lmRate p w k = sInf ((fun wTilde ↦ channelMutualInfo p wTilde) '' lmConstraintSet p w k) := rfl

/-- The image of `lmConstraintSet p w k` under `channelMutualInfo p` is bounded below by `0`. -/
theorem bddBelow_image_channelMutualInfo_lmConstraintSet (p : PMF X) (w : DiscreteChannel X Y)
    (k : X × Y → ℝ) :
    BddBelow ((fun wTilde ↦ channelMutualInfo p wTilde) '' lmConstraintSet p w k) :=
  ⟨0, by rintro _ ⟨wTilde, _, rfl⟩; exact channelMutualInfo_nonneg p wTilde⟩

/-- For every auxiliary channel `wTilde ∈ lmConstraintSet p w k`,
`lmRate p w k ≤ channelMutualInfo p wTilde`. -/
theorem lmRate_le_of_mem_lmConstraintSet {p : PMF X} {w wTilde : DiscreteChannel X Y}
    {k : X × Y → ℝ} (hw : wTilde ∈ lmConstraintSet p w k) :
    lmRate p w k ≤ channelMutualInfo p wTilde :=
  csInf_le (bddBelow_image_channelMutualInfo_lmConstraintSet p w k) ⟨wTilde, hw, rfl⟩

/-- Lower-bound characterization of `lmRate p w k`: `r ≤ lmRate p w k` if and only if
`r ≤ channelMutualInfo p wTilde` for all `wTilde ∈ lmConstraintSet p w k`. -/
theorem le_lmRate_iff {p : PMF X} {w : DiscreteChannel X Y} {k : X × Y → ℝ} {r : ℝ} :
    r ≤ lmRate p w k ↔ ∀ wTilde ∈ lmConstraintSet p w k, r ≤ channelMutualInfo p wTilde := by
  rw [lmRate_def,
    le_csInf_iff (bddBelow_image_channelMutualInfo_lmConstraintSet p w k)
      ((lmConstraintSet_nonempty p w k).image _),
    Set.forall_mem_image]

/-- The LM rate is always nonnegative: `0 ≤ lmRate p w k`. -/
theorem lmRate_nonneg (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    0 ≤ lmRate p w k :=
  le_lmRate_iff.mpr fun wTilde _ ↦ channelMutualInfo_nonneg p wTilde

/-- The LM rate never exceeds the channel mutual information:
`lmRate p w k ≤ channelMutualInfo p w`. -/
theorem lmRate_le_channelMutualInfo (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    lmRate p w k ≤ channelMutualInfo p w :=
  lmRate_le_of_mem_lmConstraintSet (self_mem_lmConstraintSet p w k)

/-- Under the maximum-likelihood decoding metric `mlDecodingMetric w`, the LM rate equals the
channel mutual information: `lmRate p w (mlDecodingMetric w) = channelMutualInfo p w`. -/
theorem lmRate_mlDecodingMetric (p : PMF X) (w : DiscreteChannel X Y) :
    lmRate p w (mlDecodingMetric w) = channelMutualInfo p w := by
  refine le_antisymm (lmRate_le_channelMutualInfo p w (mlDecodingMetric w)) ?_
  rw [le_lmRate_iff]
  intro wTilde hwTilde
  have hpos_ml : ∀ (x : X) (y : Y),
      0 < (p x).toReal * (w x y).toReal → 0 < mlDecodingMetric w (x, y) := fun x y hxy ↦
    pos_of_mul_pos_right hxy ENNReal.toReal_nonneg
  obtain ⟨hposTilde, hsum_le⟩ := sum_expectedLogMetric_le_of_mem_lmConstraintSet hwTilde hpos_ml
  have hkl : ∀ x : X,
      (p x).toReal * (∑ y : Y, (wTilde x y).toReal * Real.logb 2 (w x y).toReal) ≤
        (p x).toReal * (∑ y : Y, (wTilde x y).toReal * Real.logb 2 (wTilde x y).toReal) := by
    intro x
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
    · simp [← hpx0]
    · refine mul_le_mul_of_nonneg_left ?_ hpx_pos.le
      have hsupp : ∀ y : Y, (w x y).toReal = 0 → (wTilde x y).toReal = 0 := by
        intro y hwy0
        by_contra hne
        have hwT_pos : 0 < (wTilde x y).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
        have hpos_xy := hposTilde x y (mul_pos hpx_pos hwT_pos)
        rw [mlDecodingMetric_apply, hwy0] at hpos_xy
        exact lt_irrefl 0 hpos_xy
      have hdiv_nn : 0 ≤ discreteKLDiv (fun y ↦ (wTilde x y).toReal) (fun y ↦ (w x y).toReal) /
          Real.log 2 :=
        div_nonneg
          (discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
            (wTilde x).sum_toReal_eq_one (w x).sum_toReal_eq_one hsupp)
          log_two_pos.le
      have hdiv_eq : discreteKLDiv (fun y ↦ (wTilde x y).toReal) (fun y ↦ (w x y).toReal) /
          Real.log 2 =
          (∑ y : Y, (wTilde x y).toReal * Real.logb 2 (wTilde x y).toReal) -
            (∑ y : Y, (wTilde x y).toReal * Real.logb 2 (w x y).toReal) := by
        rw [discreteKLDiv_eq_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hwTy : (wTilde x y).toReal = 0
        · simp [hwTy]
        · have hwy : (w x y).toReal ≠ 0 := mt (hsupp y) hwTy
          rw [Real.logb, Real.logb, Real.log_div hwTy hwy]
          ring
      linarith
  have hsum_kl :
      (∑ x : X, ∑ y : Y, (p x).toReal * (wTilde x y).toReal * Real.logb 2 (w x y).toReal) ≤
        ∑ x : X, ∑ y : Y, (p x).toReal * (wTilde x y).toReal * Real.logb 2 (wTilde x y).toReal := by
    simp_rw [mul_assoc]
    rw [← Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _,
      ← Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _]
    exact Finset.sum_le_sum fun x _ ↦ hkl x
  have hcond_eq : ∀ w' : DiscreteChannel X Y,
      - ((∑ x : X, (p x).toReal * pmfShannonEntropyReal (w' x)) / Real.log 2) =
        ∑ x : X, ∑ y : Y, (p x).toReal * (w' x y).toReal * Real.logb 2 (w' x y).toReal := by
    intro w'
    rw [← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pmfShannonEntropyReal_def, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Real.negMulLog_def, Real.logb]
    ring
  rw [channelMutualInfo_def, channelMutualInfo_def, hwTilde.1, sub_div, sub_div, sub_eq_add_neg,
    sub_eq_add_neg, hcond_eq w, hcond_eq wTilde]
  simp only [mlDecodingMetric_apply] at hsum_le
  linarith

end LMRate

/-! ### Condition for zero LM rate (`lem:sketch.c0lmr`) -/

section ZeroLMRateCondition

variable {X Y : Type*}

/-- An input-independent discrete channel `fun _ ↦ q` produces output distribution `q` under any
input distribution `p : PMF X`. -/
theorem channelOutputPMF_const (p : PMF X) (q : PMF Y) :
    channelOutputPMF p (fun _ ↦ q) = q := by
  ext y
  rw [channelOutputPMF_def, PMF.bind_apply]
  simp [ENNReal.tsum_mul_right, p.tsum_coe]

/-- An input-independent discrete channel `fun _ ↦ q` has zero mutual information under any input
distribution `p : PMF X`. -/
theorem channelMutualInfo_const [Fintype X] [Fintype Y] (p : PMF X) (q : PMF Y) :
    channelMutualInfo p (fun _ ↦ q) = 0 := by
  rw [channelMutualInfo_def, channelOutputPMF_const, ← Finset.sum_mul, p.sum_toReal_eq_one,
    one_mul, sub_self, zero_div]

/-- **Condition for zero LM rate**: if `p : PMF X`, `w : DiscreteChannel X Y`, `k : X × Y → ℝ` is a
decoding metric, and there exist `a : X` and `b : Y` such that
`0 < (p a).toReal * (w a b).toReal` and `k (a, b) = 0`, then `lmRate p w k = 0`. -/
theorem lmRate_eq_zero_of_pos_of_eq_zero [Fintype X] [Fintype Y]
    (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) (hk : IsDecodingMetric k)
    (a : X) (b : Y) (hab : 0 < (p a).toReal * (w a b).toReal) (hk0 : k (a, b) = 0) :
    lmRate p w k = 0 := by
  refine le_antisymm ?_ (lmRate_nonneg p w k)
  let wTilde : DiscreteChannel X Y := fun _ ↦ channelOutputPMF p w
  have hbot : expectedLogMetric p w k = ⊥ :=
    (expectedLogMetric_eq_bot_iff_of_isDecodingMetric p w hk).mpr ⟨a, b, hab, hk0⟩
  have hmem : wTilde ∈ lmConstraintSet p w k :=
    ⟨channelOutputPMF_const p (channelOutputPMF p w), hbot ▸ bot_le⟩
  exact (lmRate_le_of_mem_lmConstraintSet hmem).trans_eq
    (channelMutualInfo_const p (channelOutputPMF p w))

/-- **Attainment of the LM rate minimum**: there exists an auxiliary channel
`wStar ∈ lmConstraintSet p w k` achieving `channelMutualInfo p wStar = lmRate p w k`, so the
infimum defining `lmRate p w k` is genuinely a minimum (`e:formulation.lmrate`). -/
theorem exists_mem_lmConstraintSet_channelMutualInfo_eq_lmRate [Fintype X] [Fintype Y]
    (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    ∃ wStar ∈ lmConstraintSet p w k, channelMutualInfo p wStar = lmRate p w k := by
  by_cases hbot : expectedLogMetric p w k = ⊥
  · let wConst : DiscreteChannel X Y := fun _ ↦ channelOutputPMF p w
    have hmem : wConst ∈ lmConstraintSet p w k :=
      ⟨channelOutputPMF_const p (channelOutputPMF p w), hbot ▸ bot_le⟩
    have h0 : lmRate p w k = 0 :=
      le_antisymm
        ((lmRate_le_of_mem_lmConstraintSet hmem).trans_eq
          (channelMutualInfo_const p (channelOutputPMF p w)))
        (lmRate_nonneg p w k)
    exact ⟨wConst, hmem, (channelMutualInfo_const p (channelOutputPMF p w)).trans h0.symm⟩
  · have hpos : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal → 0 < k (x, y) :=
      (expectedLogMetric_ne_bot_iff p w k).mp hbot
    let r₀ : ℝ := ∑ x : X, ∑ y : Y,
      (p x).toReal * (w x y).toReal * Real.logb 2 (k (x, y))
    let S : Set (X → Y → ℝ) :=
      {v | (∀ x y, 0 ≤ v x y) ∧ (∀ x, ∑ y : Y, v x y = 1) ∧
        (∀ y, ∑ x : X, (p x).toReal * v x y = (channelOutputPMF p w y).toReal) ∧
        (∀ x y, 0 < (p x).toReal → k (x, y) ≤ 0 → v x y = 0) ∧
        r₀ ≤ ∑ x : X, ∑ y : Y, (p x).toReal * v x y * Real.logb 2 (k (x, y))}
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {v : X → Y → ℝ | ∀ x y, 0 ≤ v x y} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
          isClosed_le continuous_const (by fun_prop)
      have h2 : IsClosed {v : X → Y → ℝ | ∀ x, ∑ y : Y, v x y = 1} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const
      have h3 : IsClosed {v : X → Y → ℝ |
          ∀ y, ∑ x : X, (p x).toReal * v x y = (channelOutputPMF p w y).toReal} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun y ↦ isClosed_eq (by fun_prop) continuous_const
      have h4 : IsClosed {v : X → Y → ℝ |
          ∀ x y, 0 < (p x).toReal → k (x, y) ≤ 0 → v x y = 0} := by
        simp_rw [Set.ofPred_forall]
        exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
          isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
            isClosed_eq (by fun_prop) continuous_const
      have h5 : IsClosed {v : X → Y → ℝ |
          r₀ ≤ ∑ x : X, ∑ y : Y, (p x).toReal * v x y * Real.logb 2 (k (x, y))} :=
        isClosed_le continuous_const (by fun_prop)
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    have hS_sub : S ⊆ Set.univ.pi fun _ : X ↦ Set.univ.pi fun _ : Y ↦ Set.Icc (0 : ℝ) 1 := by
      intro v hv x _ y _
      refine ⟨hv.1 x y, ?_⟩
      calc v x y ≤ ∑ y' : Y, v x y' :=
            Finset.single_le_sum (fun y' _ ↦ hv.1 x y') (Finset.mem_univ y)
        _ = 1 := hv.2.1 x
    have hS_compact : IsCompact S :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
        hS_closed hS_sub
    have hS_ne : S.Nonempty := by
      refine ⟨fun x y ↦ (w x y).toReal,
        fun _ _ ↦ ENNReal.toReal_nonneg,
        fun x ↦ (w x).sum_toReal_eq_one,
        fun y ↦ (toReal_channelOutputPMF_apply p w y).symm,
        fun x y hpx hk0 ↦ ?_, le_rfl⟩
      by_contra hne
      have hwpos : 0 < (w x y).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      exact not_lt_of_ge hk0 (hpos x y (mul_pos hpx hwpos))
    let obj : (X → Y → ℝ) → ℝ := fun v ↦
      (pmfShannonEntropyReal (channelOutputPMF p w) -
        ∑ x : X, (p x).toReal * ∑ y : Y, Real.negMulLog (v x y)) / Real.log 2
    have hobj_cont : Continuous obj := by
      dsimp [obj]
      have hneg : ∀ x y, Continuous fun v : X → Y → ℝ ↦ Real.negMulLog (v x y) := fun x y ↦
        Real.continuous_negMulLog.comp ((continuous_apply y).comp (continuous_apply x))
      fun_prop
    obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
      hS_compact.exists_isMinOn hS_ne hobj_cont.continuousOn
    let wStar : DiscreteChannel X Y := fun x ↦
      PMF.ofFintype (fun y : Y ↦ ENNReal.ofReal (vStar x y)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hvStar_mem.1 x y,
          hvStar_mem.2.1 x, ENNReal.ofReal_one])
    have hwStar_toReal : ∀ x y, (wStar x y).toReal = vStar x y := fun x y ↦
      ENNReal.toReal_ofReal (hvStar_mem.1 x y)
    have hwStar_out : channelOutputPMF p wStar = channelOutputPMF p w := by
      ext y
      apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p wStar).apply_ne_top y)
        ((channelOutputPMF p w).apply_ne_top y)).mp
      rw [toReal_channelOutputPMF_apply]
      simp_rw [hwStar_toReal]
      exact hvStar_mem.2.2.1 y
    have hwStar_pos :
        ∀ (x : X) (y : Y), 0 < (p x).toReal * (wStar x y).toReal → 0 < k (x, y) := by
      intro x y hxy
      have hpx : 0 < (p x).toReal := pos_of_mul_pos_left hxy ENNReal.toReal_nonneg
      have hwy : 0 < (wStar x y).toReal := pos_of_mul_pos_right hxy ENNReal.toReal_nonneg
      by_contra hle
      push Not at hle
      have h0 : vStar x y = 0 := hvStar_mem.2.2.2.1 x y hpx hle
      rw [hwStar_toReal, h0] at hwy
      exact lt_irrefl 0 hwy
    have hwStar_mem : wStar ∈ lmConstraintSet p w k := by
      refine ⟨hwStar_out, ?_⟩
      rw [expectedLogMetric_eq_coe_of_pos hpos, expectedLogMetric_eq_coe_of_pos hwStar_pos,
        EReal.coe_le_coe_iff]
      simp_rw [hwStar_toReal]
      exact hvStar_mem.2.2.2.2
    have hmi_eq : ∀ w' : DiscreteChannel X Y,
        channelOutputPMF p w' = channelOutputPMF p w →
          channelMutualInfo p w' = obj (fun x y ↦ (w' x y).toReal) := fun w' hw' ↦ by
      rw [channelMutualInfo_def, hw']
      rfl
    refine ⟨wStar, hwStar_mem, le_antisymm ?_ (lmRate_le_of_mem_lmConstraintSet hwStar_mem)⟩
    rw [le_lmRate_iff]
    intro wTilde hwTilde
    obtain ⟨hposTilde, hsumTilde⟩ :=
      sum_expectedLogMetric_le_of_mem_lmConstraintSet hwTilde hpos
    have hvTilde_mem : (fun x y ↦ (wTilde x y).toReal) ∈ S := by
      refine ⟨fun _ _ ↦ ENNReal.toReal_nonneg,
        fun x ↦ (wTilde x).sum_toReal_eq_one,
        fun y ↦ by rw [← toReal_channelOutputPMF_apply, hwTilde.1],
        fun x y hpx hk0 ↦ ?_, hsumTilde⟩
      by_contra hne
      have hwpos : 0 < (wTilde x y).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      exact not_lt_of_ge hk0 (hposTilde x y (mul_pos hpx hwpos))
    rw [hmi_eq wStar hwStar_out, hmi_eq wTilde hwTilde.1]
    have hfun : (fun x y ↦ (wStar x y).toReal) = vStar := by
      ext x y; exact hwStar_toReal x y
    rw [hfun]
    exact hvStar_min hvTilde_mem

/-- The LM rate `lmRate p w k` is the least element of
`(fun wTilde ↦ channelMutualInfo p wTilde) '' lmConstraintSet p w k`. -/
theorem isLeast_image_channelMutualInfo_lmConstraintSet [Fintype X] [Fintype Y]
    (p : PMF X) (w : DiscreteChannel X Y) (k : X × Y → ℝ) :
    IsLeast ((fun wTilde ↦ channelMutualInfo p wTilde) '' lmConstraintSet p w k)
      (lmRate p w k) := by
  obtain ⟨wStar, hwStar_mem, hwStar_eq⟩ :=
    exists_mem_lmConstraintSet_channelMutualInfo_eq_lmRate p w k
  refine ⟨⟨wStar, hwStar_mem, hwStar_eq⟩, ?_⟩
  rintro _ ⟨wTilde, hwTilde, rfl⟩
  exact lmRate_le_of_mem_lmConstraintSet hwTilde

end ZeroLMRateCondition

/-! ### Dual lower bounds on the LM rate and condition for high LM rate (`lem:sketch.chlmr`) -/

section HighLMRateCondition

variable {X Y : Type*} [Fintype X] [Fintype Y]

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma logb_two_rpow_mul_rpow {u θ c : ℝ} (hu : 0 < u) :
    Real.logb 2 (u ^ θ * (2 : ℝ) ^ c) = θ * Real.logb 2 u + c := by
  have hpow2 : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
  rw [Real.logb, Real.log_mul (Real.rpow_pos_of_pos hu θ).ne' hpow2.ne', Real.log_rpow hu,
    Real.log_rpow (by norm_num : (0 : ℝ) < 2), add_div, mul_div_assoc, ← Real.logb,
    mul_div_cancel_right₀ c log_two_pos'.ne']

/-- **General `(θ, a)` dual lower bound on the LM rate**: when `k` is a decoding metric that is
strictly positive on the positive-probability support of `p × w`, for every `θ ≥ 0` and
`a : X → ℝ`,
$$\sum_{x \in X} \sum_{y \in Y} p(x) w(y \mid x)
  \log_2 \frac{k(x, y)^\theta 2^{a(x)}}{\sum_{x' \in X} p(x') k(x', y)^\theta 2^{a(x')}}
  \le I_{\mathrm{LM}}(p, w, k).$$ -/
theorem sum_logb_rpow_mul_rpow_div_le_lmRate (p : PMF X) (w : DiscreteChannel X Y)
    (k : X × Y → ℝ) (hk : IsDecodingMetric k)
    (hpos : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal → 0 < k (x, y))
    {θ : ℝ} (hθ : 0 ≤ θ) (a : X → ℝ) :
    (∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal *
      Real.logb 2 ((k (x, y)) ^ θ * (2 : ℝ) ^ (a x) /
        (∑ x' : X, (p x').toReal * (k (x', y)) ^ θ * (2 : ℝ) ^ (a x')))) ≤
      lmRate p w k := by
  rw [le_lmRate_iff]
  intro wTilde hwTilde
  obtain ⟨hposTilde, hsum_k⟩ := sum_expectedLogMetric_le_of_mem_lmConstraintSet hwTilde hpos
  let g : X → Y → ℝ := fun x y ↦ (k (x, y)) ^ θ * (2 : ℝ) ^ (a x)
  let Z : Y → ℝ := fun y ↦ ∑ x' : X, (p x').toReal * g x' y
  have hg_nn : ∀ x y, 0 ≤ g x y := fun x y ↦
    mul_nonneg (Real.rpow_nonneg (hk x y) θ) (Real.rpow_pos_of_pos (by norm_num) (a x)).le
  have hg_pos : ∀ {x y}, 0 < k (x, y) → 0 < g x y := fun {x y} hkxy ↦
    mul_pos (Real.rpow_pos_of_pos hkxy θ) (Real.rpow_pos_of_pos (by norm_num) (a x))
  have hZ_pos : ∀ {x y}, 0 < (p x).toReal → 0 < k (x, y) → 0 < Z y := fun {x y} hpx hkxy ↦
    lt_of_lt_of_le (mul_pos hpx (hg_pos hkxy))
      (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * g x' y)
        (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg_nn x' y)) (Finset.mem_univ x))
  have hdecomp : ∀ (w' : DiscreteChannel X Y),
      (∀ (x : X) (y : Y), 0 < (p x).toReal * (w' x y).toReal → 0 < k (x, y)) →
        (∑ x : X, ∑ y : Y, (p x).toReal * (w' x y).toReal * Real.logb 2 (g x y / Z y)) =
          θ * (∑ x : X, ∑ y : Y, (p x).toReal * (w' x y).toReal * Real.logb 2 (k (x, y))) +
            (∑ x : X, (p x).toReal * a x) -
            (∑ y : Y, (channelOutputPMF p w' y).toReal * Real.logb 2 (Z y)) := by
    intro w' hpos'
    have hterm : ∀ (x : X) (y : Y),
        (p x).toReal * (w' x y).toReal * Real.logb 2 (g x y / Z y) =
          θ * ((p x).toReal * (w' x y).toReal * Real.logb 2 (k (x, y))) +
            (p x).toReal * (w' x y).toReal * a x -
            (p x).toReal * (w' x y).toReal * Real.logb 2 (Z y) := by
      intro x y
      rcases eq_or_lt_of_le (mul_nonneg (ENNReal.toReal_nonneg (a := p x))
        (ENNReal.toReal_nonneg (a := w' x y))) with h0 | hxy_pos
      · rw [← h0]; ring
      · have hpx_pos : 0 < (p x).toReal := pos_of_mul_pos_left hxy_pos ENNReal.toReal_nonneg
        have hk_pos : 0 < k (x, y) := hpos' x y hxy_pos
        have hg_xy : 0 < g x y := hg_pos hk_pos
        have hZ_y : 0 < Z y := hZ_pos hpx_pos hk_pos
        rw [Real.logb, Real.log_div hg_xy.ne' hZ_y.ne', sub_div, ← Real.logb, ← Real.logb,
          logb_two_rpow_mul_rpow hk_pos]
        ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hrow : (∑ y : Y, (p x).toReal * (w' x y).toReal * a x) =
          (p x).toReal * a x * ∑ y : Y, (w' x y).toReal := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hrow, (w' x).sum_toReal_eq_one, mul_one]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply]
  have hZ_eq : ∀ y : Y,
      (∑ x' : X, (p x').toReal * (k (x', y)) ^ θ * (2 : ℝ) ^ (a x')) = Z y :=
    fun y ↦ Finset.sum_congr rfl fun x' _ ↦ by dsimp [g]; ring
  simp_rw [hZ_eq]
  have hstep1 :
      (∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal * Real.logb 2 (g x y / Z y)) ≤
        ∑ x : X, ∑ y : Y, (p x).toReal * (wTilde x y).toReal * Real.logb 2 (g x y / Z y) := by
    rw [hdecomp w hpos, hdecomp wTilde hposTilde, hwTilde.1]
    linarith [mul_le_mul_of_nonneg_left hsum_k hθ]
  refine hstep1.trans ?_
  rw [channelMutualInfo_eq_sum]
  have hkl_y : ∀ y : Y,
      (∑ x : X, (p x).toReal * (wTilde x y).toReal * Real.logb 2 (g x y / Z y)) ≤
        ∑ x : X, (p x).toReal * (wTilde x y).toReal *
          Real.logb 2 ((wTilde x y).toReal / (channelOutputPMF p wTilde y).toReal) := by
    intro y
    have hpoint : ∀ x : X,
        (p x).toReal * (wTilde x y).toReal *
            (Real.log (g x y / Z y) -
              Real.log ((wTilde x y).toReal / (channelOutputPMF p wTilde y).toReal)) ≤
          (channelOutputPMF p wTilde y).toReal * (p x).toReal * g x y / Z y -
            (p x).toReal * (wTilde x y).toReal := by
      intro x
      set u : ℝ := (p x).toReal * (wTilde x y).toReal
      set v : ℝ := (channelOutputPMF p wTilde y).toReal * (p x).toReal * g x y / Z y
      have hu_nn : 0 ≤ u :=
        mul_nonneg (ENNReal.toReal_nonneg (a := p x)) (ENNReal.toReal_nonneg (a := wTilde x y))
      rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
      · have hv_nn : 0 ≤ v := div_nonneg
          (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hg_nn x y))
          (Finset.sum_nonneg fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hg_nn x' y))
        linarith [show u * (Real.log (g x y / Z y) -
          Real.log ((wTilde x y).toReal / (channelOutputPMF p wTilde y).toReal)) = 0 by
            rw [← hu0, zero_mul]]
      · have hpx_pos : 0 < (p x).toReal := pos_of_mul_pos_left hu_pos ENNReal.toReal_nonneg
        have hwT_pos : 0 < (wTilde x y).toReal := pos_of_mul_pos_right hu_pos ENNReal.toReal_nonneg
        have hq_pos : 0 < (channelOutputPMF p wTilde y).toReal := by
          rw [toReal_channelOutputPMF_apply]
          exact lt_of_lt_of_le hu_pos
            (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (wTilde x' y).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ x))
        have hk_pos : 0 < k (x, y) := hposTilde x y hu_pos
        have hg_xy : 0 < g x y := hg_pos hk_pos
        have hZ_y : 0 < Z y := hZ_pos hpx_pos hk_pos
        have hv_pos : 0 < v := div_pos (mul_pos (mul_pos hq_pos hpx_pos) hg_xy) hZ_y
        have hlog_eq : Real.log (g x y / Z y) -
            Real.log ((wTilde x y).toReal / (channelOutputPMF p wTilde y).toReal) =
            Real.log (v / u) := by
          rw [← Real.log_div (div_pos hg_xy hZ_y).ne' (div_pos hwT_pos hq_pos).ne']
          congr 1
          dsimp [u, v]
          have := hpx_pos.ne'; have := hwT_pos.ne'; have := hq_pos.ne'; have := hZ_y.ne'
          field_simp
        rw [hlog_eq]
        have hle := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)) hu_pos.le
        have hsimp : u * (v / u - 1) = v - u := by
          have := hu_pos.ne'; field_simp
        linarith
    have hsum_v : (∑ x : X, (channelOutputPMF p wTilde y).toReal * (p x).toReal * g x y / Z y) ≤
        ∑ x : X, (p x).toReal * (wTilde x y).toReal := by
      rw [← toReal_channelOutputPMF_apply]
      have hfactor :
          (∑ x : X, (channelOutputPMF p wTilde y).toReal * (p x).toReal * g x y / Z y) =
            (channelOutputPMF p wTilde y).toReal * (Z y / Z y) := by
        dsimp [Z]
        simp_rw [mul_assoc ((channelOutputPMF p wTilde y).toReal)]
        rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
      rw [hfactor]
      by_cases hZy : Z y = 0
      · rw [hZy, div_zero, mul_zero]; exact ENNReal.toReal_nonneg
      · rw [div_self hZy, mul_one]
    have hsum_diff :
        (∑ x : X, (p x).toReal * (wTilde x y).toReal *
          (Real.log (g x y / Z y) -
            Real.log ((wTilde x y).toReal / (channelOutputPMF p wTilde y).toReal))) ≤ 0 := by
      refine (Finset.sum_le_sum fun x _ ↦ hpoint x).trans ?_
      rw [Finset.sum_sub_distrib]
      linarith
    have hdiv2 := div_le_div_of_nonneg_right hsum_diff log_two_pos'.le
    rw [zero_div, Finset.sum_div] at hdiv2
    have hrew : (∑ x : X, (p x).toReal * (wTilde x y).toReal *
        (Real.log (g x y / Z y) -
          Real.log ((wTilde x y).toReal / (channelOutputPMF p wTilde y).toReal)) / Real.log 2) =
        (∑ x : X, (p x).toReal * (wTilde x y).toReal * Real.logb 2 (g x y / Z y)) -
          (∑ x : X, (p x).toReal * (wTilde x y).toReal *
            Real.logb 2 ((wTilde x y).toReal / (channelOutputPMF p wTilde y).toReal)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.logb, Real.logb]
      ring
    linarith
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun y _ ↦ hkl_y y

/-- **Support-restricted dual lower bound on the LM rate**: when `k` is a decoding metric that is
strictly positive on the positive-probability support of `p × w`, setting `θ = 1` and
`a(x) = -log₂ p(x)` yields
$$\sum_{x \in X} \sum_{y \in Y} p(x) w(y \mid x)
  \log_2 \frac{k(x, y)}{p(x) \sum_{x' : p(x') > 0} k(x', y)}
  \le I_{\mathrm{LM}}(p, w, k).$$ -/
theorem sum_logb_div_mul_sum_support_le_lmRate (p : PMF X) (w : DiscreteChannel X Y)
    (k : X × Y → ℝ) (hk : IsDecodingMetric k)
    (hpos : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal → 0 < k (x, y)) :
    (by
      classical
      exact ∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal *
        Real.logb 2 (k (x, y) /
          ((p x).toReal * ∑ x' : X with 0 < (p x').toReal, k (x', y)))) ≤
      lmRate p w k := by
  classical
  let a : X → ℝ := fun x ↦ -Real.logb 2 (p x).toReal
  have hdual := sum_logb_rpow_mul_rpow_div_le_lmRate p w k hk hpos ( zero_le_one ) a
  refine le_trans (le_of_eq ?_) hdual
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hpx0 | hpx_pos
  · simp [← hpx0]
  · congr 2
    have hpow : ∀ x' : X, 0 < (p x').toReal → (2 : ℝ) ^ (a x') = ((p x').toReal)⁻¹ := by
      intro x' hx'
      dsimp [a]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hx']
    have hdenom : (∑ x' : X, (p x').toReal * (k (x', y)) ^ (1 : ℝ) * (2 : ℝ) ^ (a x')) =
        ∑ x' : X with 0 < (p x').toReal, k (x', y) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Real.rpow_one]
      split_ifs with hx'
      · rw [hpow x' hx', mul_comm ((p x').toReal) (k (x', y)), mul_assoc,
          mul_inv_cancel₀ hx'.ne', mul_one]
      · have hpx'0 : (p x').toReal = 0 :=
          le_antisymm (not_lt.mp hx') ENNReal.toReal_nonneg
        simp [hpx'0]
    rw [hdenom, Real.rpow_one, hpow x hpx_pos, ← div_eq_mul_inv, div_div]

/-- **Full-alphabet dual lower bound on the LM rate**: when `k` is a decoding metric that is
strictly positive on the positive-probability support of `p × w`,
$$\sum_{x \in X} \sum_{y \in Y} p(x) w(y \mid x)
  \log_2 \frac{k(x, y)}{p(x) \sum_{x' \in X} k(x', y)}
  \le I_{\mathrm{LM}}(p, w, k).$$ -/
theorem sum_logb_div_mul_sum_le_lmRate (p : PMF X) (w : DiscreteChannel X Y)
    (k : X × Y → ℝ) (hk : IsDecodingMetric k)
    (hpos : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal → 0 < k (x, y)) :
    (∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal *
      Real.logb 2 (k (x, y) / ((p x).toReal * ∑ x' : X, k (x', y)))) ≤
      lmRate p w k := by
  classical
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_).trans
    (sum_logb_div_mul_sum_support_le_lmRate p w k hk hpos)
  rcases eq_or_lt_of_le (mul_nonneg (ENNReal.toReal_nonneg (a := p x))
    (ENNReal.toReal_nonneg (a := w x y))) with h0 | hxy_pos
  · rw [← h0, zero_mul, zero_mul]
  · have hpx_pos : 0 < (p x).toReal := pos_of_mul_pos_left hxy_pos ENNReal.toReal_nonneg
    have hk_pos : 0 < k (x, y) := hpos x y hxy_pos
    have hsum_supp_pos : 0 < ∑ x' : X with 0 < (p x').toReal, k (x', y) :=
      lt_of_lt_of_le hk_pos
        (Finset.single_le_sum (fun x' _ ↦ hk x' y)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx_pos⟩))
    have hsum_le : (∑ x' : X with 0 < (p x').toReal, k (x', y)) ≤ ∑ x' : X, k (x', y) :=
      Finset.sum_le_univ_sum_of_nonneg fun x' ↦ hk x' y
    have hdiv_le :
        k (x, y) / ((p x).toReal * ∑ x' : X, k (x', y)) ≤
          k (x, y) / ((p x).toReal * ∑ x' : X with 0 < (p x').toReal, k (x', y)) :=
      div_le_div_of_nonneg_left hk_pos.le (mul_pos hpx_pos hsum_supp_pos)
        (mul_le_mul_of_nonneg_left hsum_le hpx_pos.le)
    have hdiv_pos : 0 < k (x, y) / ((p x).toReal * ∑ x' : X, k (x', y)) :=
      div_pos hk_pos (mul_pos hpx_pos (lt_of_lt_of_le hsum_supp_pos hsum_le))
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) hdiv_pos hdiv_le) hxy_pos.le

/-- **Sufficient condition for a high LM rate**: if `p : PMF X`, `w : DiscreteChannel X Y`,
`k : X × Y → ℝ` is a decoding metric, `0 < ε`, and
`p(x) w(y | x) ∑_{x'} k(x', y) < 2^{ε / (|Y| (p w)(y))} (p w)(y) k(x, y)` for all `x : X` and
`y : Y` with `0 < p(x) w(y | x)`, then `channelMutualInfo p w - ε < lmRate p w k`. -/
theorem channelMutualInfo_sub_lt_lmRate (p : PMF X) (w : DiscreteChannel X Y)
    (k : X × Y → ℝ) (hk : IsDecodingMetric k) {ε : ℝ} (hε : 0 < ε)
    (hch : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal →
      (p x).toReal * (w x y).toReal * (∑ x' : X, k (x', y)) <
        (2 : ℝ) ^ (ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal)) *
          (channelOutputPMF p w y).toReal * k (x, y)) :
    channelMutualInfo p w - ε < lmRate p w k := by
  have hpos : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal → 0 < k (x, y) := by
    intro x y hxy
    have hlt := hch x y hxy
    have hsum_nn : 0 ≤ ∑ x' : X, k (x', y) := Finset.sum_nonneg fun x' _ ↦ hk x' y
    have hlhs_nn : 0 ≤ (p x).toReal * (w x y).toReal * (∑ x' : X, k (x', y)) :=
      mul_nonneg hxy.le hsum_nn
    by_contra hle
    push Not at hle
    have hk0 : k (x, y) = 0 := le_antisymm hle (hk x y)
    rw [hk0, mul_zero] at hlt
    exact not_lt_of_ge hlhs_nn hlt
  have hpoint_lt : ∀ (x : X) (y : Y), 0 < (p x).toReal * (w x y).toReal →
      (p x).toReal * (w x y).toReal *
          (Real.logb 2 ((w x y).toReal / (channelOutputPMF p w y).toReal) -
            ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal)) <
        (p x).toReal * (w x y).toReal *
          Real.logb 2 (k (x, y) / ((p x).toReal * ∑ x' : X, k (x', y))) := by
    intro x y hxy
    have hpx_pos : 0 < (p x).toReal := pos_of_mul_pos_left hxy ENNReal.toReal_nonneg
    have hwy_pos : 0 < (w x y).toReal := pos_of_mul_pos_right hxy ENNReal.toReal_nonneg
    have hq_pos : 0 < (channelOutputPMF p w y).toReal := by
      rw [toReal_channelOutputPMF_apply]
      exact lt_of_lt_of_le hxy
        (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (w x' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
    have hk_pos : 0 < k (x, y) := hpos x y hxy
    have hsum_pos : 0 < ∑ x' : X, k (x', y) :=
      lt_of_lt_of_le hk_pos (Finset.single_le_sum (fun x' _ ↦ hk x' y) (Finset.mem_univ x))
    set c : ℝ := ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal)
    have hpow_pos : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
    have hch_xy := hch x y hxy
    have hdiv_lt :
        ((w x y).toReal / (channelOutputPMF p w y).toReal) * (2 : ℝ) ^ (-c) <
          k (x, y) / ((p x).toReal * ∑ x' : X, k (x', y)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv, div_div,
        div_lt_div_iff₀ (mul_pos hq_pos hpow_pos) (mul_pos hpx_pos hsum_pos)]
      linarith
    have hlhs_pos : 0 < ((w x y).toReal / (channelOutputPMF p w y).toReal) * (2 : ℝ) ^ (-c) :=
      mul_pos (div_pos hwy_pos hq_pos) (Real.rpow_pos_of_pos (by norm_num) (-c))
    have hlog_lt :
        Real.logb 2 (((w x y).toReal / (channelOutputPMF p w y).toReal) * (2 : ℝ) ^ (-c)) <
          Real.logb 2 (k (x, y) / ((p x).toReal * ∑ x' : X, k (x', y))) :=
      (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)) hlhs_pos
        (hlhs_pos.trans hdiv_lt) hdiv_lt
    have hlog_eq :
        Real.logb 2 (((w x y).toReal / (channelOutputPMF p w y).toReal) * (2 : ℝ) ^ (-c)) =
          Real.logb 2 ((w x y).toReal / (channelOutputPMF p w y).toReal) - c := by
      have := logb_two_rpow_mul_rpow (θ := 1) (c := -c) (div_pos hwy_pos hq_pos)
      rw [Real.rpow_one, one_mul] at this
      linarith
    rw [hlog_eq] at hlog_lt
    exact mul_lt_mul_of_pos_left hlog_lt hxy
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  obtain ⟨y₀, hy₀⟩ := (w x₀).support_nonempty
  have hx₀_pos : 0 < (p x₀).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff x₀).mp hx₀) (p.apply_ne_top x₀)
  have hy₀_pos : 0 < (w x₀ y₀).toReal :=
    ENNReal.toReal_pos (((w x₀).mem_support_iff y₀).mp hy₀) ((w x₀).apply_ne_top y₀)
  have hx₀y₀_pos : 0 < (p x₀).toReal * (w x₀ y₀).toReal := mul_pos hx₀_pos hy₀_pos
  have hsum_lt :
      (∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal *
        (Real.logb 2 ((w x y).toReal / (channelOutputPMF p w y).toReal) -
          ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal))) <
        ∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal *
          Real.logb 2 (k (x, y) / ((p x).toReal * ∑ x' : X, k (x', y))) := by
    refine Finset.sum_lt_sum (fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
      ⟨x₀, Finset.mem_univ x₀, Finset.sum_lt_sum (fun y _ ↦ ?_)
        ⟨y₀, Finset.mem_univ y₀, hpoint_lt x₀ y₀ hx₀y₀_pos⟩⟩
    · rcases eq_or_lt_of_le (mul_nonneg (ENNReal.toReal_nonneg (a := p x))
        (ENNReal.toReal_nonneg (a := w x y))) with h0 | hxy_pos
      · rw [← h0, zero_mul, zero_mul]
      · exact (hpoint_lt x y hxy_pos).le
    · rcases eq_or_lt_of_le (mul_nonneg (ENNReal.toReal_nonneg (a := p x₀))
        (ENNReal.toReal_nonneg (a := w x₀ y))) with h0 | hxy_pos
      · rw [← h0, zero_mul, zero_mul]
      · exact (hpoint_lt x₀ y hxy_pos).le
  have _ : Nonempty Y := ⟨y₀⟩
  have hcardY_pos : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have heps_sum :
      (∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal *
        (ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal))) ≤ ε := by
    rw [Finset.sum_comm]
    calc (∑ y : Y, ∑ x : X, (p x).toReal * (w x y).toReal *
          (ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal)))
        = ∑ y : Y, (channelOutputPMF p w y).toReal *
            (ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal)) :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [← Finset.sum_mul, ← toReal_channelOutputPMF_apply]
      _ ≤ ∑ _y : Y, ε / (Fintype.card Y : ℝ) := Finset.sum_le_sum fun y _ ↦ by
          by_cases hqy : (channelOutputPMF p w y).toReal = 0
          · rw [hqy, zero_mul]; exact div_nonneg hε.le hcardY_pos.le
          · refine le_of_eq ?_
            have := hcardY_pos.ne'
            field_simp [hqy]
      _ = ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel₀ ε hcardY_pos.ne']
  have hlhs_le :
      channelMutualInfo p w - ε ≤
        ∑ x : X, ∑ y : Y, (p x).toReal * (w x y).toReal *
          (Real.logb 2 ((w x y).toReal / (channelOutputPMF p w y).toReal) -
            ε / ((Fintype.card Y : ℝ) * (channelOutputPMF p w y).toReal)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← channelMutualInfo_eq_sum]
    linarith
  exact (hlhs_le.trans_lt hsum_lt).trans_le (sum_logb_div_mul_sum_le_lmRate p w k hk hpos)

end HighLMRateCondition

end Papers.arxiv_2401_13202

end
