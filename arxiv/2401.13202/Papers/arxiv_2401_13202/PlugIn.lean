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

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Empirical Risk Minimization and Plug-In Decoding Metric Algorithms

Formalization of empirical distributions, empirical risk minimization, plug-in decoding metrics and
plug-in learning algorithms (Definition 1), the canonical plug-in algorithm from Section IV-A, the
zero-metric probability lower bound (Lemma 2), and the sample-complexity failure theorem for plug-in
algorithms (Theorem 1) from Sections III, IV-A, V, and Appendix B of Jiakun Liu, Wenyi Zhang, and
H. Vincent Poor, *PAC Learnability for Reliable Communication over Discrete Memoryless Channels*
(`arXiv:2401.13202v1`).

Specifically, this module develops:
- The empirical input distribution `empiricalInputPMF` (`p_s`) and empirical transition kernel
  `empiricalChannel` (`w_s`) associated with a training sample `s : Fin n → X × Y`, the joint count
  factorization `N(x, y | s) = n p_s(x) w_s(y | x)`, and the empirical risk minimization identities
  `lmRate p_s w_s k ≤ channelMutualInfo p_s w_s = lmRate p_s w_s (mlDecodingMetric w_s)`.
- Plug-in decoding metrics `IsPlugInMetric` and plug-in learning algorithms `IsPlugInAlgorithm`,
  the canonical plug-in metric `canonicalPlugInMetric` (`K_{\mathrm{PI}}`), its instantiation of
  `IsPlugInMetric` and `IsPlugInAlgorithm`, the zero-metric property on unobserved pairs of observed
  inputs, and the theorem that every plug-in metric achieves full empirical mutual information
  `lmRate p_s w_s k = channelMutualInfo p_s w_s`.
- The binomial identity `sum_Icc_choose_mul_sub_pow_mul_one_sub_pow` and the probability lower bound
  `sub_pow_le_toReal_toOuterMeasure_plugIn_eq_zero` showing that for any plug-in algorithm `A`,
  $$\mathbb{P}(A(S)(a, b) = 0) \ge (1 - p(a) w(b \mid a))^n - (1 - p(a))^n.$$
- The main negative theorem for plug-in algorithms (`exists_pmf_and_channel_plugIn_lmRate_eq_zero`),
  establishing that whenever `|X| ≥ 2`, `|Y| ≥ 2`, `0 < ε < 1`, `0 < δ < 1 / 2`, and `0 < n`, there
  exist an input distribution `p` and channel `w` with `I(p, w) > ε` under which every plug-in
  algorithm yields zero LM rate with probability strictly exceeding `δ`.

## Main declarations

- `Papers.«arxiv-2401.13202».empiricalInputPMF`, `Papers.«arxiv-2401.13202».empiricalChannel`,
  `Papers.«arxiv-2401.13202».occurrenceNumber_eq_mul_empiricalInputPMF_mul_empiricalChannel`,
  `Papers.«arxiv-2401.13202».exists_empirical_pmf_and_channel`,
  `Papers.«arxiv-2401.13202».lmRate_empirical_le_channelMutualInfo`,
  `Papers.«arxiv-2401.13202».lmRate_empirical_mlDecodingMetric`.
- `Papers.«arxiv-2401.13202».IsPlugInMetric`, `Papers.«arxiv-2401.13202».IsPlugInAlgorithm`,
  `Papers.«arxiv-2401.13202».canonicalPlugInMetric`,
  `Papers.«arxiv-2401.13202».canonicalPlugInMetric_eq_of_occurrenceNumber_eq`,
  `Papers.«arxiv-2401.13202».isPlugInMetric_canonicalPlugInMetric`,
  `Papers.«arxiv-2401.13202».isPlugInAlgorithm_canonicalPlugInMetric`,
  `Papers.«arxiv-2401.13202».IsPlugInMetric.eq_zero_of_occurrenceNumber_fst_pos`,
  `Papers.«arxiv-2401.13202».IsPlugInMetric.lmRate_empirical_eq_channelMutualInfo`,
  `Papers.«arxiv-2401.13202».IsPlugInMetric.exists_empirical_lmRate_eq_channelMutualInfo`.
- `Papers.«arxiv-2401.13202».plugInZeroSliceEvent`,
  `Papers.«arxiv-2401.13202».toReal_toOuterMeasure_plugInZeroSliceEvent`,
  `Papers.«arxiv-2401.13202».sum_toReal_toOuterMeasure_plugInZeroSliceEvent_le`,
  `Papers.«arxiv-2401.13202».sum_Icc_choose_mul_sub_pow_mul_one_sub_pow`,
  `Papers.«arxiv-2401.13202».sub_pow_le_toReal_toOuterMeasure_plugIn_eq_zero`.
- `Papers.«arxiv-2401.13202».exists_pmf_and_channel_plugIn_lmRate_eq_zero`.

## Source correspondence

In `arXiv:2401.13202v1`:
- `sections/results.tex` (lines 6–34, `\label{def:results.pia}`):
  `empiricalInputPMF`, `empiricalInputPMF_def`, `empiricalInputPMF_apply`,
  `toReal_empiricalInputPMF_apply`, `empiricalChannel`, `empiricalChannel_def`,
  `empiricalChannel_of_occurrenceNumber_pos`, `toReal_empiricalChannel_of_occurrenceNumber_pos`,
  `empiricalChannel_of_occurrenceNumber_eq_zero`,
  `toReal_empiricalChannel_of_occurrenceNumber_eq_zero`,
  `occurrenceNumber_eq_mul_empiricalInputPMF_mul_empiricalChannel`,
  `exists_empirical_pmf_and_channel`, `lmRate_empirical_le_channelMutualInfo`,
  `lmRate_empirical_mlDecodingMetric`, `neg_lmRate_empirical_mlDecodingMetric_le`,
  `IsPlugInMetric`, `isPlugInMetric_def`, `isPlugInMetric_iff`, `IsPlugInAlgorithm`,
  `isPlugInAlgorithm_def`, `isPlugInAlgorithm_iff`,
  `IsPlugInMetric.eq_zero_of_occurrenceNumber_fst_pos`,
  `IsPlugInMetric.lmRate_empirical_eq_channelMutualInfo`,
  `IsPlugInMetric.exists_empirical_lmRate_eq_channelMutualInfo`.
- `subsections/evaluations-vsa.tex` (`\label{e:evaluations.vsa.pia}`):
  `canonicalPlugInMetric`, `canonicalPlugInMetric_def`, `canonicalPlugInMetric_apply`,
  `canonicalPlugInMetric_of_occurrenceNumber_pos`,
  `canonicalPlugInMetric_of_occurrenceNumber_eq_zero`,
  `canonicalPlugInMetric_of_occurrenceNumber_eq_zero_of_card_eq_three`,
  `canonicalPlugInMetric_eq_of_occurrenceNumber_eq`,
  `mlDecodingMetric_empiricalChannel`, `isDecodingMetric_canonicalPlugInMetric`,
  `isPlugInMetric_canonicalPlugInMetric`, `isPlugInAlgorithm_canonicalPlugInMetric`.
- `sections/sketch.tex` (`\label{lem:sketch.p0m}`, `\label{e:sketch.p0m}`) and
  `subsections/lemmaproofs-p0m.tex` (`\label{u:lemmaproofs.p0m}`,
  `\label{e:lemmaproofs.p0m.psp}`, `\label{e:lemmaproofs.p0m.ppp}`,
  `\label{e:lemmaproofs.p0m.binomial}`):
  `plugInZeroSliceEvent`, `plugInZeroSliceEvent_def`, `mem_plugInZeroSliceEvent_iff`,
  `toReal_toOuterMeasure_plugInZeroSliceEvent`,
  `sum_toReal_toOuterMeasure_plugInZeroSliceEvent_le`,
  `sum_Icc_choose_mul_sub_pow_mul_one_sub_pow`,
  `sub_pow_le_toReal_toOuterMeasure_plugIn_eq_zero`.
- `sections/results.tex` (`\label{thm:results.pia}`, `\label{e:results.p0lmr}`) and
  `subsections/theoremproofs-pia.tex` (`\label{u:theoremproofs.pia}`,
  `\label{e:theoremproofs.pia.powers}`):
  `exists_pmf_and_channel_plugIn_lmRate_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2401_13202

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Empirical input distribution, empirical channel, and empirical risk minimization -/

section EmpiricalDistributions

variable {X Y : Type*} {n : ℕ}

/-- Empirical input probability mass function $p_s(x) = N(x \mid \mathbf{x}) / n$ on a finite input
alphabet `X` induced by a nonempty training sample `s : Fin n → X × Y` (`0 < n`). -/
def empiricalInputPMF [Fintype X] [DecidableEq X] (hn : 0 < n) (s : Fin n → X × Y) : PMF X :=
  PMF.ofFintype (fun x : X ↦ (occurrenceNumber x (fun i ↦ (s i).1) : ℝ≥0∞) / (n : ℝ≥0∞)) (by
    rw [← ENNReal.sum_div, show (∑ x : X, (occurrenceNumber x (fun i ↦ (s i).1) : ℝ≥0∞)) = n by
      exact_mod_cast sum_occurrenceNumber_eq (fun i ↦ (s i).1)]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n))

/-- Definitional unfolding of `empiricalInputPMF`. -/
lemma empiricalInputPMF_def [Fintype X] [DecidableEq X] (hn : 0 < n) (s : Fin n → X × Y) :
    empiricalInputPMF hn s =
      PMF.ofFintype (fun x : X ↦ (occurrenceNumber x (fun i ↦ (s i).1) : ℝ≥0∞) / (n : ℝ≥0∞)) (by
        rw [← ENNReal.sum_div, show (∑ x : X, (occurrenceNumber x (fun i ↦ (s i).1) : ℝ≥0∞)) = n by
          exact_mod_cast sum_occurrenceNumber_eq (fun i ↦ (s i).1)]
        exact ENNReal.div_self (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)) := rfl

/-- Pointwise evaluation of `empiricalInputPMF hn s` at `x : X`. -/
@[simp, grind =]
theorem empiricalInputPMF_apply [Fintype X] [DecidableEq X] (hn : 0 < n) (s : Fin n → X × Y)
    (x : X) :
    empiricalInputPMF hn s x =
      (occurrenceNumber x (fun i ↦ (s i).1) : ℝ≥0∞) / (n : ℝ≥0∞) := rfl

/-- Real-valued pointwise evaluation of `empiricalInputPMF hn s` at `x : X`. -/
@[grind =]
theorem toReal_empiricalInputPMF_apply [Fintype X] [DecidableEq X] (hn : 0 < n)
    (s : Fin n → X × Y) (x : X) :
    (empiricalInputPMF hn s x).toReal =
      (occurrenceNumber x (fun i ↦ (s i).1) : ℝ) / (n : ℝ) := by
  rw [empiricalInputPMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Empirical discrete memoryless channel $w_s : X \to \mathrm{PMF}\,Y$ induced by a training sample
`s : Fin n → X × Y`. For input symbols `x` with positive occurrence count
`0 < occurrenceNumber x (fun i ↦ (s i).1)`, `w_s(y | x) = N(x, y | s) / N(x | \mathbf{x})`; for
unobserved input symbols (`occurrenceNumber x (fun i ↦ (s i).1) = 0`), `w_s(· | x)` defaults to the
uniform distribution `PMF.uniformFintype Y`. -/
def empiricalChannel [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (s : Fin n → X × Y) : DiscreteChannel X Y :=
  fun x ↦
    if hx : 0 < occurrenceNumber x (fun i ↦ (s i).1) then
      PMF.ofFintype
        (fun y : Y ↦
          (occurrenceNumber (x, y) s : ℝ≥0∞) / (occurrenceNumber x (fun i ↦ (s i).1) : ℝ≥0∞))
        (by
          rw [← ENNReal.sum_div, show (∑ y : Y, (occurrenceNumber (x, y) s : ℝ≥0∞)) =
            occurrenceNumber x (fun i ↦ (s i).1) by exact_mod_cast sum_occurrenceNumber_fst s x]
          exact ENNReal.div_self (Nat.cast_ne_zero.mpr hx.ne') (ENNReal.natCast_ne_top _))
    else
      PMF.uniformFintype Y

/-- Definitional unfolding of `empiricalChannel`. -/
lemma empiricalChannel_def [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (s : Fin n → X × Y) :
    empiricalChannel s =
      fun x ↦
        if hx : 0 < occurrenceNumber x (fun i ↦ (s i).1) then
          PMF.ofFintype
            (fun y : Y ↦
              (occurrenceNumber (x, y) s : ℝ≥0∞) / (occurrenceNumber x (fun i ↦ (s i).1) : ℝ≥0∞))
            (by
              rw [← ENNReal.sum_div, show (∑ y : Y, (occurrenceNumber (x, y) s : ℝ≥0∞)) =
                occurrenceNumber x (fun i ↦ (s i).1) by exact_mod_cast sum_occurrenceNumber_fst s x]
              exact ENNReal.div_self (Nat.cast_ne_zero.mpr hx.ne') (ENNReal.natCast_ne_top _))
        else
          PMF.uniformFintype Y := rfl

/-- When `0 < occurrenceNumber x (fun i ↦ (s i).1)`, `empiricalChannel s x y` equals
`N(x, y | s) / N(x | \mathbf{x})` in `ℝ≥0∞`. -/
theorem empiricalChannel_of_occurrenceNumber_pos [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (s : Fin n → X × Y) {x : X} (hx : 0 < occurrenceNumber x (fun i ↦ (s i).1))
    (y : Y) :
    empiricalChannel s x y =
      (occurrenceNumber (x, y) s : ℝ≥0∞) / (occurrenceNumber x (fun i ↦ (s i).1) : ℝ≥0∞) := by
  rw [empiricalChannel_def]
  simp [hx]

/-- When `0 < occurrenceNumber x (fun i ↦ (s i).1)`, `(empiricalChannel s x y).toReal` equals the
empirical conditional frequency `(occurrenceNumber (x, y) s : ℝ) / (occurrenceNumber x ... : ℝ)`. -/
theorem toReal_empiricalChannel_of_occurrenceNumber_pos [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (s : Fin n → X × Y) {x : X} (hx : 0 < occurrenceNumber x (fun i ↦ (s i).1))
    (y : Y) :
    (empiricalChannel s x y).toReal =
      (occurrenceNumber (x, y) s : ℝ) / (occurrenceNumber x (fun i ↦ (s i).1) : ℝ) := by
  rw [empiricalChannel_of_occurrenceNumber_pos s hx y, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- When `occurrenceNumber x (fun i ↦ (s i).1) = 0`, `empiricalChannel s x` is the uniform
distribution `PMF.uniformFintype Y`. -/
theorem empiricalChannel_of_occurrenceNumber_eq_zero [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (s : Fin n → X × Y) {x : X} (hx : occurrenceNumber x (fun i ↦ (s i).1) = 0) :
    empiricalChannel s x = PMF.uniformFintype Y := by
  rw [empiricalChannel_def]
  simp [hx]

/-- When `occurrenceNumber x (fun i ↦ (s i).1) = 0`, `(empiricalChannel s x y).toReal` equals
`1 / (Fintype.card Y : ℝ)`. -/
theorem toReal_empiricalChannel_of_occurrenceNumber_eq_zero [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (s : Fin n → X × Y) {x : X}
    (hx : occurrenceNumber x (fun i ↦ (s i).1) = 0) (y : Y) :
    (empiricalChannel s x y).toReal = 1 / (Fintype.card Y : ℝ) := by
  rw [empiricalChannel_of_occurrenceNumber_eq_zero s hx, PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- If `occurrenceNumber x (fun i ↦ (s i).1) = 0`, then `occurrenceNumber (x, y) s = 0` for every
`y : Y`. -/
theorem occurrenceNumber_pair_eq_zero_of_fst_eq_zero [DecidableEq X] [DecidableEq Y]
    (s : Fin n → X × Y) {x : X} (hx : occurrenceNumber x (fun i ↦ (s i).1) = 0) (y : Y) :
    occurrenceNumber (x, y) s = 0 := by
  rw [occurrenceNumber_eq_zero_iff] at hx ⊢
  intro i hsi
  exact hx i (congrArg Prod.fst hsi)

/-- **Empirical joint occurrence factorization**: for every sample `s : Fin n → X × Y` with `0 < n`,
$$N(x, y \mid s) = n \, p_s(x) \, w_s(y \mid x).$$ -/
theorem occurrenceNumber_eq_mul_empiricalInputPMF_mul_empiricalChannel [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] (hn : 0 < n) (s : Fin n → X × Y) (x : X) (y : Y) :
    (occurrenceNumber (x, y) s : ℝ) =
      (n : ℝ) * (empiricalInputPMF hn s x).toReal * (empiricalChannel s x y).toReal := by
  rw [toReal_empiricalInputPMF_apply]
  rcases Nat.eq_zero_or_pos (occurrenceNumber x (fun i ↦ (s i).1)) with hx0 | hx_pos
  · have hxy0 := occurrenceNumber_pair_eq_zero_of_fst_eq_zero s hx0 y
    simp [hx0, hxy0]
  · rw [toReal_empiricalChannel_of_occurrenceNumber_pos s hx_pos y]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hx_ne : (occurrenceNumber x (fun i ↦ (s i).1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hx_pos.ne'
    field_simp [hn_ne, hx_ne]

/-- For every training sample `s : Fin n → X × Y` (`0 < n`), there exist an input PMF `p_s : PMF X`
and a discrete channel `w_s : DiscreteChannel X Y` satisfying
`N(x, y | s) = n p_s(x) w_s(y | x)` for all `x : X` and `y : Y`. -/
theorem exists_empirical_pmf_and_channel [Finite X] [DecidableEq X] [Finite Y] [DecidableEq Y]
    [Nonempty Y] (hn : 0 < n) (s : Fin n → X × Y) :
    ∃ (p_s : PMF X) (w_s : DiscreteChannel X Y),
      ∀ (x : X) (y : Y),
        (occurrenceNumber (x, y) s : ℝ) = (n : ℝ) * (p_s x).toReal * (w_s x y).toReal := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact ⟨empiricalInputPMF hn s, empiricalChannel s,
    occurrenceNumber_eq_mul_empiricalInputPMF_mul_empiricalChannel hn s⟩

/-- For any decoding metric `k : X × Y → ℝ`, the empirical LM rate is bounded above by the empirical
mutual information:
`lmRate (empiricalInputPMF hn s) (empiricalChannel s) k ≤
  channelMutualInfo (empiricalInputPMF hn s) (empiricalChannel s)`. -/
theorem lmRate_empirical_le_channelMutualInfo [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (hn : 0 < n) (s : Fin n → X × Y) (k : X × Y → ℝ) :
    lmRate (empiricalInputPMF hn s) (empiricalChannel s) k ≤
      channelMutualInfo (empiricalInputPMF hn s) (empiricalChannel s) :=
  lmRate_le_channelMutualInfo (empiricalInputPMF hn s) (empiricalChannel s) k

/-- The empirical maximum-likelihood metric `mlDecodingMetric (empiricalChannel s)` achieves the
empirical mutual information:
`lmRate (empiricalInputPMF hn s) (empiricalChannel s) (mlDecodingMetric (empiricalChannel s)) =
  channelMutualInfo (empiricalInputPMF hn s) (empiricalChannel s)`. -/
theorem lmRate_empirical_mlDecodingMetric [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Nonempty Y] (hn : 0 < n) (s : Fin n → X × Y) :
    lmRate (empiricalInputPMF hn s) (empiricalChannel s) (mlDecodingMetric (empiricalChannel s)) =
      channelMutualInfo (empiricalInputPMF hn s) (empiricalChannel s) :=
  lmRate_mlDecodingMetric (empiricalInputPMF hn s) (empiricalChannel s)

/-- The empirical maximum-likelihood metric `k_s = mlDecodingMetric (empiricalChannel s)` minimizes
the empirical risk `-lmRate p_s w_s k` over all functions `k : X × Y → ℝ`. -/
theorem neg_lmRate_empirical_mlDecodingMetric_le [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] (hn : 0 < n) (s : Fin n → X × Y) (k : X × Y → ℝ) :
    -lmRate (empiricalInputPMF hn s) (empiricalChannel s)
        (mlDecodingMetric (empiricalChannel s)) ≤
      -lmRate (empiricalInputPMF hn s) (empiricalChannel s) k := by
  rw [lmRate_empirical_mlDecodingMetric]
  exact neg_le_neg (lmRate_empirical_le_channelMutualInfo hn s k)

end EmpiricalDistributions

/-! ### Plug-in decoding metrics, plug-in learning algorithms, and the canonical plug-in metric -/

section PlugInAlgorithms

variable {X Y : Type*} {n : ℕ}

/-- A function `k : X × Y → ℝ` is a **plug-in decoding metric** for a training sample
`s : Fin n → X × Y` if `k` is a non-negative decoding metric (`IsDecodingMetric k`) and there exists
a probability mass function `p_s : PMF X` such that
`N(x, y | s) = n p_s(x) k(x, y)` for all `x : X` and `y : Y`. -/
def IsPlugInMetric [DecidableEq X] [DecidableEq Y] (s : Fin n → X × Y) (k : X × Y → ℝ) : Prop :=
  IsDecodingMetric k ∧
    ∃ p_s : PMF X, ∀ (x : X) (y : Y),
      (occurrenceNumber (x, y) s : ℝ) = (n : ℝ) * (p_s x).toReal * k (x, y)

/-- Definitional unfolding of `IsPlugInMetric`. -/
lemma isPlugInMetric_def [DecidableEq X] [DecidableEq Y] (s : Fin n → X × Y) (k : X × Y → ℝ) :
    IsPlugInMetric s k =
      (IsDecodingMetric k ∧
        ∃ p_s : PMF X, ∀ (x : X) (y : Y),
          (occurrenceNumber (x, y) s : ℝ) = (n : ℝ) * (p_s x).toReal * k (x, y)) := rfl

/-- Characterization of `IsPlugInMetric`. -/
@[simp, grind =]
theorem isPlugInMetric_iff [DecidableEq X] [DecidableEq Y] {s : Fin n → X × Y} {k : X × Y → ℝ} :
    IsPlugInMetric s k ↔
      IsDecodingMetric k ∧
        ∃ p_s : PMF X, ∀ (x : X) (y : Y),
          (occurrenceNumber (x, y) s : ℝ) = (n : ℝ) * (p_s x).toReal * k (x, y) := Iff.rfl

/-- Every plug-in metric is a valid non-negative decoding metric. -/
theorem IsPlugInMetric.isDecodingMetric [DecidableEq X] [DecidableEq Y] {s : Fin n → X × Y}
    {k : X × Y → ℝ} (hk : IsPlugInMetric s k) : IsDecodingMetric k :=
  hk.1

/-- Existence of the witnessing input PMF `p_s` for a plug-in metric `k`. -/
theorem IsPlugInMetric.exists_pmf [DecidableEq X] [DecidableEq Y] {s : Fin n → X × Y}
    {k : X × Y → ℝ} (hk : IsPlugInMetric s k) :
    ∃ p_s : PMF X, ∀ (x : X) (y : Y),
      (occurrenceNumber (x, y) s : ℝ) = (n : ℝ) * (p_s x).toReal * k (x, y) :=
  hk.2

/-- A learning algorithm `A : (Fin n → X × Y) → (X × Y → ℝ)` is a **plug-in algorithm** if `A s` is
a plug-in decoding metric for every training sample `s : Fin n → X × Y`. -/
def IsPlugInAlgorithm [DecidableEq X] [DecidableEq Y]
    (A : (Fin n → X × Y) → (X × Y → ℝ)) : Prop :=
  ∀ s : Fin n → X × Y, IsPlugInMetric s (A s)

/-- Definitional unfolding of `IsPlugInAlgorithm`. -/
lemma isPlugInAlgorithm_def [DecidableEq X] [DecidableEq Y]
    (A : (Fin n → X × Y) → (X × Y → ℝ)) :
    IsPlugInAlgorithm A = (∀ s : Fin n → X × Y, IsPlugInMetric s (A s)) := rfl

/-- Characterization of `IsPlugInAlgorithm`. -/
@[simp, grind =]
theorem isPlugInAlgorithm_iff [DecidableEq X] [DecidableEq Y]
    {A : (Fin n → X × Y) → (X × Y → ℝ)} :
    IsPlugInAlgorithm A ↔ ∀ s : Fin n → X × Y, IsPlugInMetric s (A s) := Iff.rfl

/-- Canonical plug-in decoding metric $K_{\mathrm{PI}}(x, y)$ returning the empirical conditional
frequency $N(x, y \mid s) / N(x \mid \mathbf{x})$ whenever $N(x \mid \mathbf{x}) > 0$, and the
uniform mass $1 / |Y|$ whenever $N(x \mid \mathbf{x}) = 0$. -/
def canonicalPlugInMetric [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (s : Fin n → X × Y) : X × Y → ℝ :=
  fun z ↦
    if 0 < occurrenceNumber z.1 (fun i ↦ (s i).1) then
      (occurrenceNumber z s : ℝ) / (occurrenceNumber z.1 (fun i ↦ (s i).1) : ℝ)
    else
      1 / (Fintype.card Y : ℝ)

/-- Definitional unfolding of `canonicalPlugInMetric`. -/
lemma canonicalPlugInMetric_def [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (s : Fin n → X × Y) :
    canonicalPlugInMetric s =
      fun z ↦
        if 0 < occurrenceNumber z.1 (fun i ↦ (s i).1) then
          (occurrenceNumber z s : ℝ) / (occurrenceNumber z.1 (fun i ↦ (s i).1) : ℝ)
        else
          1 / (Fintype.card Y : ℝ) := rfl

/-- Pointwise evaluation of `canonicalPlugInMetric s` at `z : X × Y`. -/
@[simp, grind =]
theorem canonicalPlugInMetric_apply [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (s : Fin n → X × Y) (z : X × Y) :
    canonicalPlugInMetric s z =
      if 0 < occurrenceNumber z.1 (fun i ↦ (s i).1) then
        (occurrenceNumber z s : ℝ) / (occurrenceNumber z.1 (fun i ↦ (s i).1) : ℝ)
      else
        1 / (Fintype.card Y : ℝ) := rfl

/-- When `0 < occurrenceNumber x (fun i ↦ (s i).1)`, `canonicalPlugInMetric s (x, y)` evaluates to
`(occurrenceNumber (x, y) s : ℝ) / (occurrenceNumber x (fun i ↦ (s i).1) : ℝ)`. -/
theorem canonicalPlugInMetric_of_occurrenceNumber_pos [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (s : Fin n → X × Y) {x : X} (hx : 0 < occurrenceNumber x (fun i ↦ (s i).1)) (y : Y) :
    canonicalPlugInMetric s (x, y) =
      (occurrenceNumber (x, y) s : ℝ) / (occurrenceNumber x (fun i ↦ (s i).1) : ℝ) := by
  simp [canonicalPlugInMetric_apply, hx]

/-- When `occurrenceNumber x (fun i ↦ (s i).1) = 0`, `canonicalPlugInMetric s (x, y)` evaluates to
`1 / (Fintype.card Y : ℝ)`. -/
theorem canonicalPlugInMetric_of_occurrenceNumber_eq_zero [DecidableEq X] [DecidableEq Y]
    [Fintype Y] (s : Fin n → X × Y) {x : X}
    (hx : occurrenceNumber x (fun i ↦ (s i).1) = 0) (y : Y) :
    canonicalPlugInMetric s (x, y) = 1 / (Fintype.card Y : ℝ) := by
  simp [canonicalPlugInMetric_apply, hx]

/-- When `Fintype.card Y = 3` and `occurrenceNumber x (fun i ↦ (s i).1) = 0`,
`canonicalPlugInMetric s (x, y) = 1 / 3`. -/
theorem canonicalPlugInMetric_of_occurrenceNumber_eq_zero_of_card_eq_three [DecidableEq X]
    [DecidableEq Y] [Fintype Y] (hY : Fintype.card Y = 3) (s : Fin n → X × Y) {x : X}
    (hx : occurrenceNumber x (fun i ↦ (s i).1) = 0) (y : Y) :
    canonicalPlugInMetric s (x, y) = 1 / 3 := by
  rw [canonicalPlugInMetric_of_occurrenceNumber_eq_zero s hx y, hY, Nat.cast_ofNat]

/-- `canonicalPlugInMetric` depends on the training sample only through its pair occurrence counts
`occurrenceNumber z s`. -/
theorem canonicalPlugInMetric_eq_of_occurrenceNumber_eq [DecidableEq X] [DecidableEq Y] [Fintype Y]
    {s₁ s₂ : Fin n → X × Y}
    (h : ∀ z : X × Y, occurrenceNumber z s₁ = occurrenceNumber z s₂) :
    canonicalPlugInMetric s₁ = canonicalPlugInMetric s₂ := by
  ext ⟨x, y⟩
  have hfst : occurrenceNumber x (fun i ↦ (s₁ i).1) = occurrenceNumber x (fun i ↦ (s₂ i).1) := by
    rw [← sum_occurrenceNumber_fst s₁ x, ← sum_occurrenceNumber_fst s₂ x]
    exact Finset.sum_congr rfl fun y' _ ↦ h (x, y')
  simp only [canonicalPlugInMetric_apply, h (x, y), hfst]

/-- On a nonempty finite output alphabet `Y`, the maximum-likelihood decoding metric of the
empirical channel `empiricalChannel s` coincides with `canonicalPlugInMetric s`. -/
theorem mlDecodingMetric_empiricalChannel [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (s : Fin n → X × Y) :
    mlDecodingMetric (empiricalChannel s) = canonicalPlugInMetric s := by
  ext ⟨x, y⟩
  rw [mlDecodingMetric_apply, canonicalPlugInMetric_apply]
  rcases Nat.eq_zero_or_pos (occurrenceNumber x (fun i ↦ (s i).1)) with hx0 | hx_pos
  · simp [hx0, toReal_empiricalChannel_of_occurrenceNumber_eq_zero s hx0 y]
  · simp [hx_pos, toReal_empiricalChannel_of_occurrenceNumber_pos s hx_pos y]

/-- `canonicalPlugInMetric s` is always a valid non-negative decoding metric. -/
theorem isDecodingMetric_canonicalPlugInMetric [DecidableEq X] [DecidableEq Y] [Fintype Y]
    (s : Fin n → X × Y) : IsDecodingMetric (canonicalPlugInMetric s) := by
  intro x y
  rw [canonicalPlugInMetric_apply]
  split_ifs <;> positivity

/-- For every sample `s : Fin n → X × Y` with `0 < n`, `canonicalPlugInMetric s` is a plug-in
decoding metric. -/
theorem isPlugInMetric_canonicalPlugInMetric [Finite X] [DecidableEq X] [DecidableEq Y]
    [Fintype Y] (hn : 0 < n) (s : Fin n → X × Y) :
    IsPlugInMetric s (canonicalPlugInMetric s) := by
  let _ := Fintype.ofFinite X
  have _ : Nonempty Y := ⟨(s ⟨0, hn⟩).2⟩
  rw [← mlDecodingMetric_empiricalChannel s]
  refine ⟨isDecodingMetric_mlDecodingMetric (empiricalChannel s), empiricalInputPMF hn s, ?_⟩
  intro x y
  exact occurrenceNumber_eq_mul_empiricalInputPMF_mul_empiricalChannel hn s x y

/-- When `0 < n`, `canonicalPlugInMetric` defines a plug-in learning algorithm. -/
theorem isPlugInAlgorithm_canonicalPlugInMetric [Finite X] [DecidableEq X] [DecidableEq Y]
    [Fintype Y] (hn : 0 < n) :
    IsPlugInAlgorithm (canonicalPlugInMetric : (Fin n → X × Y) → (X × Y → ℝ)) :=
  fun s ↦ isPlugInMetric_canonicalPlugInMetric hn s

/-- **Zero-metric property of plug-in metrics on unobserved pairs of observed inputs**: if `k` is a
plug-in metric for `s : Fin n → X × Y`, symbol `a : X` occurs at least once as a first coordinate in
`s` (`0 < occurrenceNumber a (fun i ↦ (s i).1)`), and pair `(a, b)` does not occur in `s`
(`occurrenceNumber (a, b) s = 0`), then `k (a, b) = 0`. -/
theorem IsPlugInMetric.eq_zero_of_occurrenceNumber_fst_pos [DecidableEq X] [DecidableEq Y]
    {s : Fin n → X × Y} {k : X × Y → ℝ} (hk : IsPlugInMetric s k) {a : X} {b : Y}
    (ha : 0 < occurrenceNumber a (fun i ↦ (s i).1)) (hab : occurrenceNumber (a, b) s = 0) :
    k (a, b) = 0 := by
  obtain ⟨_, p_s, hp_s⟩ := hk
  obtain ⟨i, hi⟩ := occurrenceNumber_pos_iff.mp ha
  have hi_pair : 0 < occurrenceNumber (a, (s i).2) s :=
    occurrenceNumber_pos_iff.mpr ⟨i, Prod.ext hi rfl⟩
  have hpos_pair : 0 < (occurrenceNumber (a, (s i).2) s : ℝ) := Nat.cast_pos.mpr hi_pair
  rw [hp_s a (s i).2] at hpos_pair
  have hnpa_ne : (n : ℝ) * (p_s a).toReal ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hpos_pair
    exact lt_irrefl 0 hpos_pair
  have hab_eq := hp_s a b
  rw [hab, Nat.cast_zero] at hab_eq
  exact (mul_eq_zero.mp hab_eq.symm).resolve_left hnpa_ne

/-- **Every plug-in metric minimizes empirical risk**: for any sample `s : Fin n → X × Y` with
`0 < n` and any plug-in decoding metric `k` (`IsPlugInMetric s k`), `k` achieves the full empirical
mutual information:
`lmRate (empiricalInputPMF hn s) (empiricalChannel s) k =
  channelMutualInfo (empiricalInputPMF hn s) (empiricalChannel s)`. -/
theorem IsPlugInMetric.lmRate_empirical_eq_channelMutualInfo [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] (hn : 0 < n) {s : Fin n → X × Y} {k : X × Y → ℝ}
    (hk : IsPlugInMetric s k) :
    lmRate (empiricalInputPMF hn s) (empiricalChannel s) k =
      channelMutualInfo (empiricalInputPMF hn s) (empiricalChannel s) := by
  let p_emp := empiricalInputPMF hn s
  let w_emp := empiricalChannel s
  refine le_antisymm (lmRate_le_channelMutualInfo p_emp w_emp k) ?_
  obtain ⟨hk_dec, p_s, hp_s⟩ := hk
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hprod : ∀ (x : X) (y : Y),
      (p_emp x).toReal * (w_emp x y).toReal = (p_s x).toReal * k (x, y) := by
    intro x y
    have h1 := occurrenceNumber_eq_mul_empiricalInputPMF_mul_empiricalChannel hn s x y
    have h2 := hp_s x y
    have h3 : (n : ℝ) * ((p_emp x).toReal * (w_emp x y).toReal) =
        (n : ℝ) * ((p_s x).toReal * k (x, y)) := by
      linarith
    exact mul_left_cancel₀ hn_ne h3
  have hpos : ∀ (x : X) (y : Y),
      0 < (p_emp x).toReal * (w_emp x y).toReal → 0 < k (x, y) := by
    intro x y hxy
    rw [hprod x y] at hxy
    exact pos_of_mul_pos_right hxy ENNReal.toReal_nonneg
  have hps_pos : ∀ x : X, 0 < (p_emp x).toReal → 0 < (p_s x).toReal := by
    intro x hpx
    have hx_cnt : 0 < occurrenceNumber x (fun i ↦ (s i).1) := by
      by_contra hnot
      have hx0 : occurrenceNumber x (fun i ↦ (s i).1) = 0 := Nat.eq_zero_of_not_pos hnot
      have hpx' : 0 < (empiricalInputPMF hn s x).toReal := hpx
      rw [toReal_empiricalInputPMF_apply, hx0, Nat.cast_zero, zero_div] at hpx'
      exact lt_irrefl 0 hpx'
    obtain ⟨i, hi⟩ := occurrenceNumber_pos_iff.mp hx_cnt
    have hpair_pos : 0 < (occurrenceNumber (x, (s i).2) s : ℝ) :=
      Nat.cast_pos.mpr (occurrenceNumber_pos_iff.mpr ⟨i, Prod.ext hi rfl⟩)
    rw [hp_s x (s i).2, mul_assoc] at hpair_pos
    have hmul_pos : 0 < (p_s x).toReal * k (x, (s i).2) :=
      pos_of_mul_pos_right hpair_pos (Nat.cast_nonneg n)
    exact pos_of_mul_pos_left hmul_pos (hk_dec x (s i).2)
  let a : X → ℝ := fun x ↦
    if 0 < (p_emp x).toReal then Real.logb 2 ((p_s x).toReal / (p_emp x).toReal) else 0
  have hscaled : ∀ (x : X) (y : Y), 0 < (p_emp x).toReal →
      (k (x, y)) ^ (1 : ℝ) * (2 : ℝ) ^ (a x) = (w_emp x y).toReal := by
    intro x y hpx
    have hps_x : 0 < (p_s x).toReal := hps_pos x hpx
    have ha_x : a x = Real.logb 2 ((p_s x).toReal / (p_emp x).toReal) := by simp [a, hpx]
    rw [Real.rpow_one, ha_x, Real.rpow_logb (by norm_num) (by norm_num) (div_pos hps_x hpx)]
    have hpx_ne : (p_emp x).toReal ≠ 0 := hpx.ne'
    calc
      k (x, y) * ((p_s x).toReal / (p_emp x).toReal) =
          ((p_s x).toReal * k (x, y)) / (p_emp x).toReal := by ring
      _ = ((p_emp x).toReal * (w_emp x y).toReal) / (p_emp x).toReal := by rw [← hprod x y]
      _ = (w_emp x y).toReal := mul_div_cancel_left₀ _ hpx_ne
  have hdenom : ∀ y : Y,
      (∑ x' : X, (p_emp x').toReal * (k (x', y)) ^ (1 : ℝ) * (2 : ℝ) ^ (a x')) =
        (channelOutputPMF p_emp w_emp y).toReal := by
    intro y
    rw [toReal_channelOutputPMF_apply]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p_emp x')) with hpx0 | hpx_pos
    · rw [← hpx0, zero_mul, zero_mul, zero_mul]
    · rw [mul_assoc, hscaled x' y hpx_pos]
  have hbound := sum_logb_rpow_mul_rpow_div_le_lmRate p_emp w_emp k hk_dec hpos zero_le_one a
  refine (le_of_eq ?_).trans hbound
  rw [channelMutualInfo_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p_emp x)) with hpx0 | hpx_pos
  · rw [← hpx0, zero_mul, zero_mul, zero_mul]
  · rw [hscaled x y hpx_pos, hdenom y]

/-- Every plug-in metric `k` on a training sample `s : Fin n → X × Y` (`0 < n`) admits an empirical
input distribution `p_s` and empirical channel `w_s` satisfying `N(x, y | s) = n p_s(x) w_s(y | x)`
for all `x, y` and `lmRate p_s w_s k = channelMutualInfo p_s w_s`. -/
theorem IsPlugInMetric.exists_empirical_lmRate_eq_channelMutualInfo [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] (hn : 0 < n) {s : Fin n → X × Y} {k : X × Y → ℝ}
    (hk : IsPlugInMetric s k) :
    ∃ (p_s : PMF X) (w_s : DiscreteChannel X Y),
      (∀ (x : X) (y : Y),
        (occurrenceNumber (x, y) s : ℝ) = (n : ℝ) * (p_s x).toReal * (w_s x y).toReal) ∧
        lmRate p_s w_s k = channelMutualInfo p_s w_s :=
  ⟨empiricalInputPMF hn s, empiricalChannel s,
    occurrenceNumber_eq_mul_empiricalInputPMF_mul_empiricalChannel hn s,
    hk.lmRate_empirical_eq_channelMutualInfo hn⟩

end PlugInAlgorithms

/-! ### Zero-metric probability lower bound for plug-in algorithms (`lem:sketch.p0m`) -/

section ZeroMetricProbabilityBound

variable {X Y : Type*}

/-- **Binomial expansion identity for zero-metric probability**: for any input distribution
`p : PMF X`, discrete channel `w : DiscreteChannel X Y`, pair `(a, b) : X × Y`, and `n : ℕ`,
$$\sum_{m = 1}^n \binom{n}{m} (p(a) - p(a) w(b \mid a))^m (1 - p(a))^{n - m}
  = (1 - p(a) w(b \mid a))^n - (1 - p(a))^n.$$ -/
theorem sum_Icc_choose_mul_sub_pow_mul_one_sub_pow (p : PMF X) (w : DiscreteChannel X Y)
    (a : X) (b : Y) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n,
      (Nat.choose n m : ℝ) *
        ((p a).toReal - (p a).toReal * (w a b).toReal) ^ m *
        (1 - (p a).toReal) ^ (n - m)) =
      (1 - (p a).toReal * (w a b).toReal) ^ n - (1 - (p a).toReal) ^ n := by
  set u : ℝ := (p a).toReal - (p a).toReal * (w a b).toReal
  set v : ℝ := 1 - (p a).toReal
  have huv : u + v = 1 - (p a).toReal * (w a b).toReal := by dsimp [u, v]; ring
  have hpow := add_pow u v n
  rw [huv] at hpow
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [hrange, Finset.sum_insert h0_not_mem] at hpow
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hpow
  have hcongr :
      (∑ m ∈ Finset.Icc 1 n, (Nat.choose n m : ℝ) * u ^ m * v ^ (n - m)) =
        ∑ m ∈ Finset.Icc 1 n, u ^ m * v ^ (n - m) * (Nat.choose n m : ℝ) :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  linarith

private lemma toOuterMeasure_ne_top {Ω : Type*} (μ : PMF Ω) (E : Set Ω) :
    μ.toOuterMeasure E ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt (μ.toOuterMeasure.mono (Set.subset_univ E)) ?_)
  change μ.toOuterMeasure Set.univ < ⊤
  rw [PMF.toOuterMeasure_apply, Set.indicator_univ, μ.tsum_coe]
  exact ENNReal.one_lt_top

private lemma toReal_toOuterMeasure_finset_le {Ω : Type*} (μ : PMF Ω)
    (F : Finset Ω) {E : Set Ω} (hFE : (F : Set Ω) ⊆ E) :
    (∑ ω ∈ F, (μ ω).toReal) ≤ (μ.toOuterMeasure E).toReal := by
  classical
  have hmono : μ.toOuterMeasure (F : Set Ω) ≤ μ.toOuterMeasure E :=
    μ.toOuterMeasure.mono hFE
  have hle := ENNReal.toReal_mono (toOuterMeasure_ne_top μ E) hmono
  have hF_eq : (μ.toOuterMeasure (F : Set Ω)).toReal = ∑ ω ∈ F, (μ ω).toReal := by
    rw [PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum fun ω _ ↦ μ.apply_ne_top ω]
  rwa [hF_eq] at hle

private lemma sum_piFinset_toReal_pi {α : Type*} (q : PMF α)
    (S : Finset α) (n : ℕ) :
    (∑ s ∈ Fintype.piFinset (fun _ : Fin n ↦ S),
      (PMF.pi (fun _ : Fin n ↦ q) s).toReal) =
      (∑ z ∈ S, (q z).toReal) ^ n := by
  classical
  have hterm : ∀ s : Fin n → α,
      (PMF.pi (fun _ : Fin n ↦ q) s).toReal = ∏ i : Fin n, (q (s i)).toReal := fun s ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum (t := fun _ : Fin n ↦ S)
      (f := fun _ : Fin n ↦ fun z : α ↦ (q z).toReal),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For a subset of sample indices `Λ : Finset (Fin n)` and a pair `(a, b) : X × Y`, the slice event
$A_\Lambda = \{s : \mathrm{Fin}\,n \to X \times Y \mid
  (\forall i \in \Lambda,\, (s_i).1 = a \wedge (s_i).2 \neq b) \wedge
  (\forall i \notin \Lambda,\, (s_i).1 \neq a)\}$
on which `a` occurs as the first coordinate at exactly the indices in `Λ` and never co-occurs with
second coordinate `b`. -/
def plugInZeroSliceEvent {n : ℕ} (a : X) (b : Y) (Λ : Finset (Fin n)) :
    Set (Fin n → X × Y) :=
  {s : Fin n → X × Y |
    (∀ i ∈ Λ, (s i).1 = a ∧ (s i).2 ≠ b) ∧ (∀ i ∉ Λ, (s i).1 ≠ a)}

/-- Definitional unfolding of `plugInZeroSliceEvent`. -/
lemma plugInZeroSliceEvent_def {n : ℕ} (a : X) (b : Y) (Λ : Finset (Fin n)) :
    plugInZeroSliceEvent a b Λ =
      {s : Fin n → X × Y |
        (∀ i ∈ Λ, (s i).1 = a ∧ (s i).2 ≠ b) ∧ (∀ i ∉ Λ, (s i).1 ≠ a)} := rfl

/-- Membership characterization for `plugInZeroSliceEvent a b Λ`. -/
@[simp, grind =]
theorem mem_plugInZeroSliceEvent_iff {n : ℕ} {a : X} {b : Y} {Λ : Finset (Fin n)}
    {s : Fin n → X × Y} :
    s ∈ plugInZeroSliceEvent a b Λ ↔
      (∀ i ∈ Λ, (s i).1 = a ∧ (s i).2 ≠ b) ∧ (∀ i ∉ Λ, (s i).1 ≠ a) := Iff.rfl

private lemma coe_piFinset_plugInZeroSliceEvent [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {n : ℕ} (a : X) (b : Y) (Λ : Finset (Fin n)) :
    ((Fintype.piFinset fun i : Fin n ↦
        if i ∈ Λ then Finset.univ.filter (fun z : X × Y ↦ z.1 = a ∧ z.2 ≠ b)
        else Finset.univ.filter (fun z : X × Y ↦ z.1 ≠ a) : Finset (Fin n → X × Y)) :
      Set (Fin n → X × Y)) = plugInZeroSliceEvent a b Λ := by
  ext s
  simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_plugInZeroSliceEvent_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
  · have hi' := h i
    simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    exact hi'
  · have hi' := h i
    simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    exact hi'
  · by_cases hi : i ∈ Λ <;> [simp [hi, h1 i hi]; simp [hi, h2 i hi]]

private lemma sum_filter_fst_ne_toReal_channelJointPMF [Fintype X] [DecidableEq X] [Fintype Y]
    (p : PMF X) (w : DiscreteChannel X Y) (a : X) :
    (∑ z ∈ Finset.univ.filter (fun z : X × Y ↦ z.1 ≠ a),
      (channelJointPMF p w z).toReal) = 1 - (p a).toReal := by
  classical
  let q : PMF (X × Y) := channelJointPMF p w
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (X × Y))
    (fun z : X × Y ↦ z.1 ≠ a) (fun z ↦ (q z).toReal)
  rw [q.sum_toReal_eq_one] at hsplit
  have hcomp : (∑ z ∈ Finset.univ.filter (fun z : X × Y ↦ ¬z.1 ≠ a), (q z).toReal) =
      (p a).toReal := by
    have hfilter : Finset.univ.filter (fun z : X × Y ↦ ¬z.1 ≠ a) =
        Finset.univ.image (Prod.mk a) := by ext ⟨x, y⟩; simp [eq_comm]
    rw [hfilter, Finset.sum_image fun y₁ _ y₂ _ h ↦ congrArg Prod.snd h]
    simp_rw [q, channelJointPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum,
      (w a).sum_toReal_eq_one, mul_one]
  linarith

/-- **Exact probability of each slice event `plugInZeroSliceEvent a b Λ`**: for every subset
`Λ : Finset (Fin n)`,
$$\mathbb{P}_{S \sim (p \times w)^n}(S \in A_\Lambda)
  = (p(a) - p(a) w(b \mid a))^{|\Lambda|} (1 - p(a))^{n - |\Lambda|}.$$ -/
theorem toReal_toOuterMeasure_plugInZeroSliceEvent [Finite X] [Finite Y]
    {n : ℕ} (p : PMF X) (w : DiscreteChannel X Y) (a : X) (b : Y)
    (Λ : Finset (Fin n)) :
    ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
      (plugInZeroSliceEvent a b Λ)).toReal =
      ((p a).toReal - (p a).toReal * (w a b).toReal) ^ Λ.card *
        (1 - (p a).toReal) ^ (n - Λ.card) := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let q : PMF (X × Y) := channelJointPMF p w
  let Z : Finset (X × Y) := Finset.univ.filter fun z : X × Y ↦ z.1 = a ∧ z.2 ≠ b
  let S₂ : Finset (X × Y) := Finset.univ.filter fun z : X × Y ↦ z.1 ≠ a
  have hsum_Z : (∑ z ∈ Z, (q z).toReal) = (p a).toReal - (p a).toReal * (w a b).toReal := by
    have hZ_eq : Z = (Finset.univ.erase b).image (Prod.mk a) := by
      ext ⟨x, y⟩; simp [Z, eq_comm, and_comm]
    rw [hZ_eq, Finset.sum_image fun y₁ _ y₂ _ h ↦ congrArg Prod.snd h]
    simp_rw [q, channelJointPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum]
    have hadd := Finset.add_sum_erase (Finset.univ : Finset Y) (fun y ↦ (w a y).toReal)
      (Finset.mem_univ b)
    rw [(w a).sum_toReal_eq_one] at hadd
    have hsum_erase : (∑ y ∈ Finset.univ.erase b, (w a y).toReal) = 1 - (w a b).toReal := by
      linarith
    rw [hsum_erase]; ring
  have hsum_S₂ : (∑ z ∈ S₂, (q z).toReal) = 1 - (p a).toReal :=
    sum_filter_fst_ne_toReal_channelJointPMF p w a
  rw [← coe_piFinset_plugInZeroSliceEvent a b Λ, PMF.toOuterMeasure_apply_finset,
    ENNReal.toReal_sum fun s _ ↦ (PMF.pi fun _ : Fin n ↦ q).apply_ne_top s]
  have hterm : ∀ s : Fin n → X × Y,
      (PMF.pi (fun _ : Fin n ↦ q) s).toReal = ∏ i : Fin n, (q (s i)).toReal := fun s ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum (t := fun i : Fin n ↦ if i ∈ Λ then Z else S₂)
      (f := fun _ : Fin n ↦ fun z : X × Y ↦ (q z).toReal)]
  have hfactor : ∀ i : Fin n,
      (∑ z ∈ (if i ∈ Λ then Z else S₂), (q z).toReal) =
        if i ∈ Λ then (p a).toReal - (p a).toReal * (w a b).toReal else 1 - (p a).toReal :=
    fun _ ↦ by split_ifs <;> [exact hsum_Z; exact hsum_S₂]
  simp_rw [hfactor, Finset.prod_ite, Finset.prod_const]
  have hfilter_pos : (Finset.univ.filter fun i : Fin n ↦ i ∈ Λ) = Λ := by ext i; simp
  have hfilter_neg : (Finset.univ.filter fun i : Fin n ↦ i ∉ Λ) = Λᶜ := by ext i; simp
  rw [hfilter_pos, hfilter_neg, Finset.card_compl, Fintype.card_fin]

/-- **Slice-event sum lower bound for zero plug-in metric probability**: for any plug-in learning
algorithm `A` (`IsPlugInAlgorithm A`),
$$\sum_{\Lambda \subseteq \mathrm{Fin}\,n,\, \Lambda \neq \emptyset}
    \mathbb{P}_{S \sim (p \times w)^n}(S \in A_\Lambda)
  \le \mathbb{P}_{S \sim (p \times w)^n}(A(S)(a, b) = 0).$$ -/
theorem sum_toReal_toOuterMeasure_plugInZeroSliceEvent_le [Finite X] [DecidableEq X] [Finite Y]
    [DecidableEq Y] (p : PMF X) (w : DiscreteChannel X Y) (a : X) (b : Y) (n : ℕ)
    (A : (Fin n → X × Y) → (X × Y → ℝ)) (hA : IsPlugInAlgorithm A) :
    (∑ Λ ∈ Finset.univ.filter (fun Λ : Finset (Fin n) ↦ Λ.Nonempty),
      ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
        (plugInZeroSliceEvent a b Λ)).toReal) ≤
      ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
        {s : Fin n → X × Y | A s (a, b) = 0}).toReal := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let μ : PMF (Fin n → X × Y) := PMF.pi fun _ : Fin n ↦ channelJointPMF p w
  let Z : Finset (X × Y) := Finset.univ.filter fun z : X × Y ↦ z.1 = a ∧ z.2 ≠ b
  let S₂ : Finset (X × Y) := Finset.univ.filter fun z : X × Y ↦ z.1 ≠ a
  let F : Finset (Fin n) → Finset (Fin n → X × Y) := fun Λ ↦
    Fintype.piFinset fun i : Fin n ↦ if i ∈ Λ then Z else S₂
  let G : Finset (Finset (Fin n)) := Finset.univ.filter fun Λ : Finset (Fin n) ↦ Λ.Nonempty
  have hF_set : ∀ Λ : Finset (Fin n), (F Λ : Set (Fin n → X × Y)) = plugInZeroSliceEvent a b Λ :=
    coe_piFinset_plugInZeroSliceEvent a b
  have hdisj : (G : Set (Finset (Fin n))).PairwiseDisjoint F := by
    intro Λ₁ _ Λ₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    apply hne; ext i
    rw [← Finset.mem_coe, hF_set] at hs₁ hs₂
    exact ⟨fun hi₁ ↦ by_contra fun hi₂ ↦ hs₂.2 i hi₂ (hs₁.1 i hi₁).1,
      fun hi₂ ↦ by_contra fun hi₁ ↦ hs₁.2 i hi₁ (hs₂.1 i hi₂).1⟩
  have hsub : ((G.biUnion F : Finset (Fin n → X × Y)) : Set (Fin n → X × Y)) ⊆
      {s : Fin n → X × Y | A s (a, b) = 0} := by
    intro s hs
    rw [Finset.mem_coe, Finset.mem_biUnion] at hs
    rcases hs with ⟨Λ, hΛG, hsF⟩
    obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hΛG).2
    rw [← Finset.mem_coe, hF_set, mem_plugInZeroSliceEvent_iff] at hsF
    have ha_pos : 0 < occurrenceNumber a (fun i ↦ (s i).1) :=
      occurrenceNumber_pos_iff.mpr ⟨i₀, (hsF.1 i₀ hi₀).1⟩
    have hab_zero : occurrenceNumber (a, b) s = 0 :=
      occurrenceNumber_eq_zero_iff.mpr fun i hsi ↦
        if hi : i ∈ Λ then (hsF.1 i hi).2 (congrArg Prod.snd hsi)
        else hsF.2 i hi (congrArg Prod.fst hsi)
    exact (hA s).eq_zero_of_occurrenceNumber_fst_pos ha_pos hab_zero
  have hsum_eq :
      (∑ Λ ∈ G, (μ.toOuterMeasure (plugInZeroSliceEvent a b Λ)).toReal) =
        ∑ s ∈ G.biUnion F, (μ s).toReal := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [← hF_set Λ, PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum fun s _ ↦ μ.apply_ne_top s]
  rw [hsum_eq]
  exact toReal_toOuterMeasure_finset_le μ (G.biUnion F) hsub

/-- **Probability lower bound for a zero metric under a plug-in algorithm**: for any input
distribution `p : PMF X`, discrete channel `w : DiscreteChannel X Y`, pair `(a, b) : X × Y`, sample
size `n : ℕ`, and plug-in learning algorithm `A : (Fin n → X × Y) → (X × Y → ℝ)`
(`IsPlugInAlgorithm A`),
$$(1 - p(a) w(b \mid a))^n - (1 - p(a))^n \le \mathbb{P}_{S \sim (p \times w)^n}(A(S)(a, b) = 0).$$
-/
theorem sub_pow_le_toReal_toOuterMeasure_plugIn_eq_zero [Finite X] [DecidableEq X] [Finite Y]
    [DecidableEq Y] (p : PMF X) (w : DiscreteChannel X Y) (a : X) (b : Y) (n : ℕ)
    (A : (Fin n → X × Y) → (X × Y → ℝ)) (hA : IsPlugInAlgorithm A) :
    (1 - (p a).toReal * (w a b).toReal) ^ n - (1 - (p a).toReal) ^ n ≤
      ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
        {s : Fin n → X × Y | A s (a, b) = 0}).toReal := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let q : PMF (X × Y) := channelJointPMF p w
  let S₁ : Finset (X × Y) := Finset.univ.filter fun z : X × Y ↦ z ≠ (a, b)
  let S₂ : Finset (X × Y) := Finset.univ.filter fun z : X × Y ↦ z.1 ≠ a
  have hS₂_sub_S₁ : S₂ ⊆ S₁ := fun z hz ↦ by
    simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact fun hzab ↦ hz (congrArg Prod.fst hzab)
  let F₁ : Finset (Fin n → X × Y) := Fintype.piFinset fun _ : Fin n ↦ S₁
  let F₂ : Finset (Fin n → X × Y) := Fintype.piFinset fun _ : Fin n ↦ S₂
  have hF₂_sub_F₁ : F₂ ⊆ F₁ := fun s hs ↦ by
    simp only [F₁, F₂, Fintype.mem_piFinset] at hs ⊢
    exact fun i ↦ hS₂_sub_S₁ (hs i)
  have hsub_event : ((F₁ \ F₂ : Finset (Fin n → X × Y)) : Set (Fin n → X × Y)) ⊆
      {s : Fin n → X × Y | A s (a, b) = 0} := by
    intro s hs
    simp only [Finset.mem_coe, Finset.mem_sdiff, F₁, F₂, Fintype.mem_piFinset, S₁, S₂,
      Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_ne_iff] at hs
    rcases hs with ⟨hno_ab, ⟨i, hsi_a⟩⟩
    exact (hA s).eq_zero_of_occurrenceNumber_fst_pos (occurrenceNumber_pos_iff.mpr ⟨i, hsi_a⟩)
      (occurrenceNumber_eq_zero_iff.mpr hno_ab)
  have hsum_S₁ : (∑ z ∈ S₁, (q z).toReal) = 1 - (p a).toReal * (w a b).toReal := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (X × Y))
      (fun z : X × Y ↦ z ≠ (a, b)) (fun z ↦ (q z).toReal)
    rw [q.sum_toReal_eq_one] at hsplit
    have hcomp : Finset.univ.filter (fun z : X × Y ↦ ¬z ≠ (a, b)) = {(a, b)} := by ext z; simp
    rw [hcomp, Finset.sum_singleton] at hsplit
    dsimp [q] at hsplit
    rw [channelJointPMF_apply, ENNReal.toReal_mul] at hsplit
    dsimp [S₁]; linarith
  have hF_diff :
      (∑ s ∈ F₁ \ F₂, (PMF.pi (fun _ : Fin n ↦ q) s).toReal) =
        (1 - (p a).toReal * (w a b).toReal) ^ n - (1 - (p a).toReal) ^ n := by
    rw [Finset.sum_sdiff_eq_sub hF₂_sub_F₁, sum_piFinset_toReal_pi, sum_piFinset_toReal_pi,
      hsum_S₁, sum_filter_fst_ne_toReal_channelJointPMF p w a]
  rw [← hF_diff]
  exact toReal_toOuterMeasure_finset_le (PMF.pi fun _ : Fin n ↦ q) (F₁ \ F₂) hsub_event

end ZeroMetricProbabilityBound

/-! ### Failure theorem for plug-in decoding metric algorithms (`thm:results.pia`) -/

section TheoremPlugInFailure

variable {X Y : Type*}

private def twoPointPMF {α : Type*} (u v : α) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : PMF α :=
  (PMF.pure u).mix (a := Real.toNNReal τ) (b := Real.toNNReal (1 - τ))
    (by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal τ hτ0,
        Real.coe_toNNReal (1 - τ) (sub_nonneg.mpr hτ1), add_sub_cancel, NNReal.coe_one])
    (PMF.pure v)

private lemma toReal_twoPointPMF_apply {α : Type*} [DecidableEq α] (u v : α) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (z : α) :
    (twoPointPMF u v τ hτ0 hτ1 z).toReal =
      τ * (if z = u then 1 else 0) + (1 - τ) * (if z = v then 1 else 0) := by
  rw [twoPointPMF, PMF.mix_apply, PMF.pure_apply, PMF.pure_apply,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by split_ifs <;> simp))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (by split_ifs <;> simp)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.coe_toNNReal τ hτ0, Real.coe_toNNReal (1 - τ) (sub_nonneg.mpr hτ1)]
  congr 1 <;> (split_ifs <;> simp)

private lemma toReal_twoPointPMF_fst {α : Type*} (u v : α) (huv : u ≠ v) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (twoPointPMF u v τ hτ0 hτ1 u).toReal = τ := by
  classical
  rw [toReal_twoPointPMF_apply]
  simp [huv]

private lemma toReal_twoPointPMF_snd {α : Type*} (u v : α) (huv : u ≠ v) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (twoPointPMF u v τ hτ0 hτ1 v).toReal = 1 - τ := by
  classical
  rw [toReal_twoPointPMF_apply]
  simp [huv.symm]

private lemma toReal_twoPointPMF_of_ne {α : Type*} (u v : α) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {z : α} (hzu : z ≠ u) (hzv : z ≠ v) :
    (twoPointPMF u v τ hτ0 hτ1 z).toReal = 0 := by
  classical
  rw [toReal_twoPointPMF_apply]
  simp [hzu, hzv]

private lemma pmfShannonEntropyReal_twoPointPMF {α : Type*} [Fintype α] (u v : α) (huv : u ≠ v)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    pmfShannonEntropyReal (twoPointPMF u v τ hτ0 hτ1) =
      Real.log 2 * Real.qaryEntropyBase 2 τ := by
  classical
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfShannonEntropyReal_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    mul_div_cancel₀ _ hlog2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hsum :
      (∑ z : α, Real.negMulLog (twoPointPMF u v τ hτ0 hτ1 z).toReal) =
        ∑ z ∈ ({u, v} : Finset α), Real.negMulLog (twoPointPMF u v τ hτ0 hτ1 z).toReal := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro z _ hz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [toReal_twoPointPMF_of_ne u v τ hτ0 hτ1 hz.1 hz.2, Real.negMulLog_zero]
  rw [hsum, Finset.sum_pair huv, toReal_twoPointPMF_fst u v huv τ hτ0 hτ1,
    toReal_twoPointPMF_snd u v huv τ hτ0 hτ1]

private lemma exists_tau_for_plugIn_failure {ε δ : ℝ} (hε₁ : ε < 1) (hδ₁ : δ < 1 / 2)
    {n : ℕ} (hn : 0 < n) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧
      ε < 1 - Real.qaryEntropyBase 2 τ ∧
      δ < (1 - τ / 2) ^ n - (1 / 2 : ℝ) ^ n := by
  let f₁ : ℝ → ℝ := fun τ ↦ 1 - Real.qaryEntropyBase 2 τ
  let f₂ : ℝ → ℝ := fun τ ↦ (1 - τ / 2) ^ n - (1 / 2 : ℝ) ^ n
  have hf₁_cont : Continuous f₁ := continuous_const.sub (Real.qaryEntropyBase_continuous 2)
  have hf₂_cont : Continuous f₂ := by dsimp [f₂]; fun_prop
  have hf₁_zero : ε < f₁ 0 := by
    dsimp [f₁]
    rw [Real.qaryEntropyBase_zero, sub_zero]
    exact hε₁
  have hf₂_zero : δ < f₂ 0 := by
    dsimp [f₂]
    rw [zero_div, sub_zero, one_pow]
    have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    rw [pow_one] at hpow_le
    linarith
  have hopen : IsOpen {τ : ℝ | ε < f₁ τ ∧ δ < f₂ τ} :=
    (isOpen_lt continuous_const hf₁_cont).inter (isOpen_lt continuous_const hf₂_cont)
  have hmem0 : (0 : ℝ) ∈ {τ : ℝ | ε < f₁ τ ∧ δ < f₂ τ} := ⟨hf₁_zero, hf₂_zero⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  let τ : ℝ := min (r / 2) (1 / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hr_pos) (by norm_num)
  have hτ_lt_one : τ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hτ_ball : τ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  obtain ⟨hτ_f₁, hτ_f₂⟩ := hr_ball hτ_ball
  exact ⟨τ, hτ_pos, hτ_lt_one, hτ_f₁, hτ_f₂⟩

/-- **Failure of plug-in decoding metric algorithms**: if `|X| ≥ 2`, `|Y| ≥ 2`, `ε < 1`,
`δ < 1 / 2`, and `0 < n` (in particular for `0 < ε < 1` and `0 < δ < 1 / 2`), then there exist an
input probability mass function `p : PMF X` and a discrete memoryless channel
`w : DiscreteChannel X Y` such that:
1. `ε < channelMutualInfo p w`, and
2. for every plug-in learning algorithm `A : (Fin n → X × Y) → (X × Y → ℝ)`
   (`IsPlugInAlgorithm A`),
   $$\delta < \mathbb{P}_{S \sim (p \times w)^n}\!\left(I_{\mathrm{LM}}(p, w, A(S)) = 0\right).$$
-/
theorem exists_pmf_and_channel_plugIn_lmRate_eq_zero [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (hX : 2 ≤ Fintype.card X) (hY : 2 ≤ Fintype.card Y) {ε δ : ℝ}
    (hε₁ : ε < 1) (hδ₁ : δ < 1 / 2) {n : ℕ} (hn : 0 < n) :
    ∃ (p : PMF X) (w : DiscreteChannel X Y),
      ε < channelMutualInfo p w ∧
        ∀ A : (Fin n → X × Y) → (X × Y → ℝ), IsPlugInAlgorithm A →
          δ < ((PMF.pi fun _ : Fin n ↦ channelJointPMF p w).toOuterMeasure
            {s : Fin n → X × Y | lmRate p w (A s) = 0}).toReal := by
  have hX_nontriv : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hY_nontriv : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, a', haa'⟩ := hX_nontriv
  obtain ⟨b, b', hbb'⟩ := hY_nontriv
  obtain ⟨τ, hτ0, hτ1, hτ_mi, hτ_pow⟩ := exists_tau_for_plugIn_failure hε₁ hδ₁ hn
  let p : PMF X := twoPointPMF a a' (1 / 2) (by norm_num) (by norm_num)
  let w : DiscreteChannel X Y := fun x ↦
    if x = a then
      twoPointPMF b b' τ hτ0.le hτ1.le
    else
      twoPointPMF b' b τ hτ0.le hτ1.le
  have hpa : (p a).toReal = 1 / 2 := toReal_twoPointPMF_fst a a' haa' (1 / 2) _ _
  have hpa' : (p a').toReal = 1 / 2 := by
    have h := toReal_twoPointPMF_snd a a' haa' (1 / 2) (by norm_num) (by norm_num)
    norm_num at h
    exact h
  have hp_other : ∀ x : X, x ≠ a → x ≠ a' → (p x).toReal = 0 := fun x hxa hxa' ↦
    toReal_twoPointPMF_of_ne a a' (1 / 2) _ _ hxa hxa'
  have hwab : (w a b).toReal = τ := by
    have hwa : w a = twoPointPMF b b' τ hτ0.le hτ1.le := by simp [w]
    rw [hwa, toReal_twoPointPMF_fst b b' hbb' τ hτ0.le hτ1.le]
  have hout : channelOutputPMF p w = twoPointPMF b b' (1 / 2) (by norm_num) (by norm_num) := by
    ext y
    apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF p w).apply_ne_top y)
      ((twoPointPMF b b' (1 / 2) (by norm_num) (by norm_num)).apply_ne_top y)).mp
    rw [toReal_channelOutputPMF_apply]
    have hsum_x :
        (∑ x : X, (p x).toReal * (w x y).toReal) =
          (p a).toReal * (w a y).toReal + (p a').toReal * (w a' y).toReal := by
      have hsub :
          (∑ x : X, (p x).toReal * (w x y).toReal) =
            ∑ x ∈ ({a, a'} : Finset X), (p x).toReal * (w x y).toReal := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [hp_other x hx.1 hx.2, zero_mul]
      rw [hsub, Finset.sum_pair haa']
    rw [hsum_x, hpa, hpa']
    have hwa : (w a y).toReal = (twoPointPMF b b' τ hτ0.le hτ1.le y).toReal := by
      simp [w]
    have hwa' : (w a' y).toReal = (twoPointPMF b' b τ hτ0.le hτ1.le y).toReal := by
      simp [w, haa'.symm]
    rw [hwa, hwa',
      toReal_twoPointPMF_apply b b' τ hτ0.le hτ1.le y,
      toReal_twoPointPMF_apply b' b τ hτ0.le hτ1.le y,
      toReal_twoPointPMF_apply b b' (1 / 2) (by norm_num) (by norm_num) y]
    ring
  have hent_out : pmfShannonEntropyReal (channelOutputPMF p w) = Real.log 2 := by
    rw [hout, pmfShannonEntropyReal_twoPointPMF b b' hbb' (1 / 2) (by norm_num) (by norm_num),
      Real.qaryEntropyBase_two_half, mul_one]
  have hent_w : ∀ x : X, pmfShannonEntropyReal (w x) = Real.log 2 * Real.qaryEntropyBase 2 τ := by
    intro x
    dsimp [w]
    split_ifs with hxa
    · exact pmfShannonEntropyReal_twoPointPMF b b' hbb' τ hτ0.le hτ1.le
    · exact pmfShannonEntropyReal_twoPointPMF b' b hbb'.symm τ hτ0.le hτ1.le
  have hmi_eq : channelMutualInfo p w = 1 - Real.qaryEntropyBase 2 τ := by
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [channelMutualInfo_def, hent_out]
    simp_rw [hent_w, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    rw [sub_div, div_self hlog2, mul_div_cancel_left₀ _ hlog2]
  refine ⟨p, w, hmi_eq ▸ hτ_mi, ?_⟩
  intro A hA
  have hpab_pos : 0 < (p a).toReal * (w a b).toReal := by
    rw [hpa, hwab]
    positivity
  have hsub_zero :
      {s : Fin n → X × Y | A s (a, b) = 0} ⊆ {s : Fin n → X × Y | lmRate p w (A s) = 0} := by
    intro s hs
    exact lmRate_eq_zero_of_pos_of_eq_zero p w (A s) (hA s).isDecodingMetric a b hpab_pos hs
  let μ := PMF.pi fun _ : Fin n ↦ channelJointPMF p w
  have hprob_mono :
      (μ.toOuterMeasure {s : Fin n → X × Y | A s (a, b) = 0}).toReal ≤
        (μ.toOuterMeasure {s : Fin n → X × Y | lmRate p w (A s) = 0}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub_zero)
  have hlem2 := sub_pow_le_toReal_toOuterMeasure_plugIn_eq_zero p w a b n A hA
  rw [hpa, hwab, show (1 / 2 : ℝ) * τ = τ / 2 by ring,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] at hlem2
  exact hτ_pow.trans_le (hlem2.trans hprob_mono)

end TheoremPlugInFailure

end Papers.arxiv_2401_13202

end
