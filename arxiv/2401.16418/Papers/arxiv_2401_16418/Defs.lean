module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Leconte, "Boolean Logic as an Error
   feedback mechanism", arXiv:2401.16418, https://arxiv.org/abs/2401.16418. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Logic Error-Feedback Optimizer: Core Definitions

Core definitions and algebraic properties for Louis Leconte,
*Boolean Logic as an Error feedback mechanism* (`arXiv:2401.16418`, Section 2, `main.tex:186-226`).

## Main definitions

- `Papers.arxiv_2401_16418.relu`: rectified linear unit `max x 0`.
- `Papers.arxiv_2401_16418.binarySign`: binary sign taking values in `{-1, +1}`.
- `Papers.arxiv_2401_16418.boolQuantizerCoord`, `Papers.arxiv_2401_16418.boolQuantizer`:
  the Boolean Logic quantizer `Q₁` from equation (4) (`eq:quantizers`, `main.tex:215`).
- `Papers.arxiv_2401_16418.boolQuantizerCoordRealSign`,
  `Papers.arxiv_2401_16418.boolQuantizerRealSign`: companion variant using `Real.sign`.
- `Papers.arxiv_2401_16418.signQuantizer`: deterministic sign quantizer `Q₀` (`main.tex:216`).
- `Papers.arxiv_2401_16418.IsBooleanVec`: predicate `w ∈ {-1, +1}^d`.
- `Papers.arxiv_2401_16418.accumulator`, `Papers.arxiv_2401_16418.quantizedUpdate`,
  `Papers.arxiv_2401_16418.preQuantWeight`, `Papers.arxiv_2401_16418.quantError`,
  `Papers.arxiv_2401_16418.virtualIterate`: derived sequences of Algorithm 3 (`alg:EquivOptim`,
  `main.tex:200-207`) and equation (5) (`eq:ht`, `main.tex:224`).

## Main results

- `Papers.arxiv_2401_16418.boolQuantizerCoord_eq_zero_of_mul_le_one`,
  `Papers.arxiv_2401_16418.boolQuantizerCoord_eq_self_of_one_lt_mul`:
  exact activation threshold characterization (`main.tex:220`).
- `Papers.arxiv_2401_16418.boolQuantizer_flip_eq`,
  `Papers.arxiv_2401_16418.boolQuantizer_reset_eq`:
  equivalence of Algorithm 3 (`alg:EquivOptim`) with the Boolean flip/reset rules (`main.tex:220`).
- `Papers.arxiv_2401_16418.one_sub_preQuant_sq_le_abs`,
  `Papers.arxiv_2401_16418.one_sub_preQuant_sq_add_div_sq_le_one`:
  coordinatewise quantization-variance bound and flip/error trade-off inequality.
- `Papers.arxiv_2401_16418.virtualIterate_sub_eq`:
  exact virtual iterate recursion `x_{t+1} - x_t = h_t - η g_t` (`main.tex:367-380`).
-/

public section

namespace Papers.arxiv_2401_16418

open MeasureTheory
open scoped RealInnerProductSpace

/-- Rectified linear unit `ReLU(x) = max x 0`, used in equation (4) (`eq:quantizers`,
`main.tex:215`). -/
def relu (x : ℝ) : ℝ := max x 0

/-- Binary sign function taking values in `{-1, +1}`, sending positive reals to `1` and
non-positive reals to `-1` (matching `main.tex:215-220,349`). -/
noncomputable def binarySign (x : ℝ) : ℝ := if 0 < x then 1 else -1

/-- Coordinatewise Boolean Logic quantizer `Q₁(m, w)` from equation (4) (`eq:quantizers`,
`main.tex:215`) using `binarySign`:
`w * (ReLU(w * m - 1) + (1 / 2) * sign(w * m - 1) + 1 / 2)`. -/
noncomputable def boolQuantizerCoord (m w : ℝ) : ℝ :=
  w * (relu (w * m - 1) + (1 / 2 : ℝ) * binarySign (w * m - 1) + 1 / 2)

/-- Companion coordinatewise Boolean Logic quantizer `Q₁(m, w)` using Mathlib's `Real.sign`
(where `Real.sign 0 = 0`). -/
noncomputable def boolQuantizerCoordRealSign (m w : ℝ) : ℝ :=
  w * (relu (w * m - 1) + (1 / 2 : ℝ) * Real.sign (w * m - 1) + 1 / 2)

/-- Vector Boolean Logic quantizer `Q₁ : ℝ^d × ℝ^d → ℝ^d` applying `boolQuantizerCoord`
coordinatewise (`eq:quantizers`, `main.tex:215`). -/
noncomputable def boolQuantizer {d : ℕ} (m w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ boolQuantizerCoord (m i) (w i))

/-- Companion vector Boolean Logic quantizer `Q₁` applying `boolQuantizerCoordRealSign`
coordinatewise. -/
noncomputable def boolQuantizerRealSign {d : ℕ} (m w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ boolQuantizerCoordRealSign (m i) (w i))

/-- Deterministic sign quantizer `Q₀(w) = sign(w)` applied coordinatewise (`eq:quantizers`,
`main.tex:216`). -/
noncomputable def signQuantizer {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ binarySign (w i))

/-- Predicate asserting that every coordinate of `w ∈ ℝ^d` lies in the binary codebook
`{-1, +1}` (`main.tex:118,220,269`). -/
def IsBooleanVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ i : Fin d, w i = 1 ∨ w i = -1

/-- Accumulator sequence `m_t = η g_t + e_t` from Algorithm 3 (`alg:EquivOptim`,
`main.tex:203`). -/
def accumulator {d : ℕ} {Ω : Type*} (η : ℝ)
    (e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  η • g t ω + e t ω

/-- Quantized update sequence `Δ_t = Q₁(m_t, w_t)` from Algorithm 3 (`alg:EquivOptim`,
`main.tex:204`). -/
def quantizedUpdate {d : ℕ} {Ω : Type*}
    (Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  Q₁ (accumulator η e g t ω) (w t ω)

/-- Pre-quantization weight sequence `u_t = w_t - Δ_t` (`main.tex:205,224,337`). -/
def preQuantWeight {d : ℕ} {Ω : Type*}
    (Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  w t ω - quantizedUpdate Q₁ η e g w t ω

/-- Parameter quantization error `h_t = w_{t+1} - (w_t - Δ_t)` from equation (5) (`eq:ht`,
`main.tex:224`), where `w_{t+1} = Q₀(w_t - Δ_t)`. -/
def quantError {d : ℕ} {Ω : Type*}
    (Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  w (t + 1) ω - preQuantWeight Q₁ η e g w t ω

/-- Virtual iterate sequence `x_t = w_t - e_t` used in the proof of Theorem 3.1
(`main.tex:365`). -/
def virtualIterate {d : ℕ} {Ω : Type*}
    (w e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  w t ω - e t ω

/-! ### Basic properties of `relu`, `binarySign`, and `boolQuantizerCoord` -/

/-- `relu x` is always nonnegative. -/
lemma relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

/-- `relu x = x` for nonnegative `x`. -/
lemma relu_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

/-- `relu x = 0` for nonpositive `x`. -/
lemma relu_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

/-- `relu` is Borel measurable. -/
@[fun_prop]
lemma measurable_relu : Measurable relu := measurable_id.max measurable_const

/-- `binarySign x = 1` when `0 < x`. -/
lemma binarySign_eq_one_of_pos {x : ℝ} (hx : 0 < x) : binarySign x = 1 := by
  unfold binarySign
  exact ite_eq_left hx

/-- `binarySign x = -1` when `x ≤ 0`. -/
lemma binarySign_eq_neg_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : binarySign x = -1 := by
  unfold binarySign
  exact ite_eq_right (not_lt.mpr hx)

/-- `binarySign` always takes values in `{-1, +1}`. -/
lemma binarySign_eq_one_or_neg_one (x : ℝ) : binarySign x = 1 ∨ binarySign x = -1 := by
  by_cases hx : 0 < x
  · exact Or.inl (binarySign_eq_one_of_pos hx)
  · exact Or.inr (binarySign_eq_neg_one_of_nonpos (not_lt.mp hx))

/-- The square of `binarySign x` is `1`. -/
lemma binarySign_sq (x : ℝ) : binarySign x ^ 2 = 1 := by
  rcases binarySign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- `binarySign` is Borel measurable. -/
@[fun_prop]
lemma measurable_binarySign : Measurable binarySign :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

/-- Coordinate evaluation of `boolQuantizer`. -/
lemma boolQuantizer_apply {d : ℕ} (m w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    boolQuantizer m w i = boolQuantizerCoord (m i) (w i) := by
  rfl

/-- Coordinate evaluation of `boolQuantizerRealSign`. -/
lemma boolQuantizerRealSign_apply {d : ℕ} (m w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    boolQuantizerRealSign m w i = boolQuantizerCoordRealSign (m i) (w i) := by
  rfl

/-- Coordinate evaluation of `signQuantizer`. -/
lemma signQuantizer_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signQuantizer w i = binarySign (w i) := by
  rfl

/-- Every output of `signQuantizer` is a Boolean vector in `{-1, +1}^d`. -/
lemma isBooleanVec_signQuantizer {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    IsBooleanVec (signQuantizer w) :=
  fun i ↦ binarySign_eq_one_or_neg_one (w i)

/-- Characterization of `IsBooleanVec` in terms of coordinates. -/
lemma isBooleanVec_iff {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} :
    IsBooleanVec w ↔ ∀ i : Fin d, w i = 1 ∨ w i = -1 := by
  rfl

/-- Every coordinate of a Boolean vector is `1` or `-1`. -/
lemma IsBooleanVec.coord {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : IsBooleanVec w)
    (i : Fin d) : w i = 1 ∨ w i = -1 :=
  hw i

/-- Every coordinate of a Boolean vector squares to `1`. -/
lemma IsBooleanVec.sq_eq_one {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : IsBooleanVec w)
    (i : Fin d) : w i ^ 2 = 1 := by
  rcases hw i with h | h <;> simp [h]

/-- Every coordinate of a Boolean vector has absolute value `1`. -/
lemma IsBooleanVec.abs_eq_one {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : IsBooleanVec w)
    (i : Fin d) : |w i| = 1 := by
  rcases hw i with h | h <;> simp [h]

/-- The squared Euclidean norm of a Boolean vector in `ℝ^d` equals `d`. -/
lemma IsBooleanVec.norm_sq_eq {d : ℕ} {w : EuclideanSpace ℝ (Fin d)} (hw : IsBooleanVec w) :
    ‖w‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [hw.sq_eq_one]

/-- When `w * m ≤ 1`, the Boolean Logic quantizer outputs `0` (`main.tex:220,349`). -/
theorem boolQuantizerCoord_eq_zero_of_mul_le_one {m w : ℝ} (h : w * m ≤ 1) :
    boolQuantizerCoord m w = 0 := by
  unfold boolQuantizerCoord
  have hsub : w * m - 1 ≤ 0 := sub_nonpos.mpr h
  rw [relu_eq_zero_of_nonpos hsub, binarySign_eq_neg_one_of_nonpos hsub]
  ring

/-- When `w ∈ {-1, +1}` and `w * m > 1`, the Boolean Logic quantizer outputs `m`
(`main.tex:215,220`). -/
theorem boolQuantizerCoord_eq_self_of_one_lt_mul {m w : ℝ} (hw : w = 1 ∨ w = -1) (h : 1 < w * m) :
    boolQuantizerCoord m w = m := by
  unfold boolQuantizerCoord
  have hsub : 0 < w * m - 1 := sub_pos.mpr h
  rw [relu_eq_of_nonneg hsub.le, binarySign_eq_one_of_pos hsub]
  rcases hw with rfl | rfl <;> ring

/-- Equivalence with the discrete flipping rule (`main.tex:220`):
`Q₀(w - Q₁(m, w))` flips `w` to `-w` iff `w * m > 1` (i.e. `|m| > 1` and `sign m = sign w`),
and otherwise leaves `w` unchanged. -/
theorem boolQuantizer_flip_eq {m w : ℝ} (hw : w = 1 ∨ w = -1) :
    binarySign (w - boolQuantizerCoord m w) = if 1 < w * m then -w else w := by
  by_cases h : 1 < w * m
  · rw [ite_eq_left h, boolQuantizerCoord_eq_self_of_one_lt_mul hw h]
    rcases hw with rfl | rfl
    · have hm : 1 < m := by linarith
      rw [binarySign_eq_neg_one_of_nonpos (by linarith)]
    · have hm : m < -1 := by linarith
      rw [binarySign_eq_one_of_pos (by linarith)]
      ring
  · rw [ite_eq_right h, boolQuantizerCoord_eq_zero_of_mul_le_one (not_lt.mp h), sub_zero]
    rcases hw with rfl | rfl
    · exact binarySign_eq_one_of_pos (by norm_num)
    · exact binarySign_eq_neg_one_of_nonpos (by norm_num)

/-- Equivalence with the accumulator reset rule (`main.tex:220`):
`m - Q₁(m, w)` resets to `0` iff `w * m > 1`, and otherwise keeps `m`. -/
theorem boolQuantizer_reset_eq {m w : ℝ} (hw : w = 1 ∨ w = -1) :
    m - boolQuantizerCoord m w = if 1 < w * m then 0 else m := by
  by_cases h : 1 < w * m
  · rw [ite_eq_left h, boolQuantizerCoord_eq_self_of_one_lt_mul hw h, sub_self]
  · rw [ite_eq_right h, boolQuantizerCoord_eq_zero_of_mul_le_one (not_lt.mp h), sub_zero]

/-- Coordinatewise bound `|Q₁(m, w)| ≤ |m|` for Boolean weights `w ∈ {-1, +1}`. -/
lemma abs_boolQuantizerCoord_le {m w : ℝ} (hw : w = 1 ∨ w = -1) :
    |boolQuantizerCoord m w| ≤ |m| := by
  by_cases h : 1 < w * m
  · rw [boolQuantizerCoord_eq_self_of_one_lt_mul hw h]
  · rw [boolQuantizerCoord_eq_zero_of_mul_le_one (not_lt.mp h), abs_zero]
    exact abs_nonneg m

/-- Coordinatewise bound `|m - Q₁(m, w)| ≤ |m|` for Boolean weights `w ∈ {-1, +1}`. -/
lemma abs_sub_boolQuantizerCoord_le {m w : ℝ} (hw : w = 1 ∨ w = -1) :
    |m - boolQuantizerCoord m w| ≤ |m| := by
  rw [boolQuantizer_reset_eq hw]
  split_ifs
  · simp [abs_nonneg]
  · exact le_rfl

/-- Key pointwise inequality of Lemma 3.2 (`lem:boundedht`, `main.tex:345-354`):
for `w ∈ {-1, +1}`, `1 - (w - Q₁(m, w)) ^ 2 ≤ |m|`. -/
theorem one_sub_preQuant_sq_le_abs {m w : ℝ} (hw : w = 1 ∨ w = -1) :
    1 - (w - boolQuantizerCoord m w) ^ 2 ≤ |m| := by
  by_cases h : 1 < w * m
  · rw [boolQuantizerCoord_eq_self_of_one_lt_mul hw h]
    rcases hw with rfl | rfl
    · have hm : 1 < m := by linarith
      rw [abs_of_pos (by linarith)]
      nlinarith
    · have hm : m < -1 := by linarith
      rw [abs_of_neg (by linarith)]
      nlinarith
  · rw [boolQuantizerCoord_eq_zero_of_mul_le_one (not_lt.mp h), sub_zero]
    rcases hw with rfl | rfl <;> simp [abs_nonneg]

/-- Key coordinatewise quantization-variance / error-feedback trade-off for `boolQuantizerCoord`:
for `w ∈ {-1, +1}` and `|m| ≤ B` with `0 < B`,
`(1 - (w - Q₁(m, w)) ^ 2) + (m - Q₁(m, w)) ^ 2 / B ^ 2 ≤ 1`. -/
theorem one_sub_preQuant_sq_add_div_sq_le_one {m w B : ℝ} (hw : w = 1 ∨ w = -1)
    (hB : 0 < B) (hm : |m| ≤ B) :
    (1 - (w - boolQuantizerCoord m w) ^ 2) + (m - boolQuantizerCoord m w) ^ 2 / B ^ 2 ≤ 1 := by
  by_cases h : 1 < w * m
  · rw [boolQuantizerCoord_eq_self_of_one_lt_mul hw h, sub_self, zero_pow two_ne_zero, zero_div,
      add_zero]
    nlinarith [sq_nonneg (w - m)]
  · rw [boolQuantizerCoord_eq_zero_of_mul_le_one (not_lt.mp h), sub_zero, sub_zero]
    have hw2 : w ^ 2 = 1 := by rcases hw with rfl | rfl <;> norm_num
    rw [hw2, sub_self, zero_add]
    rw [div_le_one (sq_pos_of_pos hB)]
    have hm2 : |m| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg m]
    simpa [sq_abs] using hm2

/-! ### Companion results for the `Real.sign` variant `boolQuantizerCoordRealSign` -/

/-- Under Mathlib's `Real.sign` convention (`Real.sign 0 = 0`), the pointwise bound of Lemma 3.2
still holds everywhere for `w ∈ {-1, +1}`. -/
theorem one_sub_preQuantRealSign_sq_le_abs {m w : ℝ} (hw : w = 1 ∨ w = -1) :
    1 - (w - boolQuantizerCoordRealSign m w) ^ 2 ≤ |m| := by
  unfold boolQuantizerCoordRealSign
  rcases lt_trichotomy (w * m) 1 with hlt | heq | hgt
  · have hsub : w * m - 1 < 0 := sub_neg.mpr hlt
    rw [relu_eq_zero_of_nonpos hsub.le, Real.sign_of_neg hsub]
    rcases hw with rfl | rfl <;> norm_num
  · have hsub : w * m - 1 = 0 := sub_eq_zero.mpr heq
    rw [hsub, relu_eq_zero_of_nonpos le_rfl, Real.sign_zero]
    rcases hw with rfl | rfl
    · have hm : m = 1 := by linarith
      rw [hm]; norm_num
    · have hm : m = -1 := by linarith
      rw [hm]; norm_num
  · have hsub : 0 < w * m - 1 := sub_pos.mpr hgt
    rw [relu_eq_of_nonneg hsub.le, Real.sign_of_pos hsub]
    rcases hw with rfl | rfl
    · have hm : 1 < m := by linarith
      rw [abs_of_pos (by linarith)]
      nlinarith
    · have hm : m < -1 := by linarith
      rw [abs_of_neg (by linarith)]
      nlinarith

/-- Under Mathlib's `Real.sign` convention, the coordinatewise quantization-variance /
error-feedback trade-off still holds for all `w ∈ {-1, +1}`, `0 < B`, and `|m| ≤ B`. -/
theorem one_sub_preQuantRealSign_sq_add_div_sq_le_one {m w B : ℝ} (hw : w = 1 ∨ w = -1)
    (hB : 0 < B) (hm : |m| ≤ B) :
    (1 - (w - boolQuantizerCoordRealSign m w) ^ 2) +
      (m - boolQuantizerCoordRealSign m w) ^ 2 / B ^ 2 ≤ 1 := by
  unfold boolQuantizerCoordRealSign
  rcases lt_trichotomy (w * m) 1 with hlt | heq | hgt
  · have hsub : w * m - 1 < 0 := sub_neg.mpr hlt
    rw [relu_eq_zero_of_nonpos hsub.le, Real.sign_of_neg hsub]
    have hq : w * (0 + 1 / 2 * -1 + 1 / 2) = 0 := by ring
    rw [hq, sub_zero, sub_zero]
    have hw2 : w ^ 2 = 1 := by rcases hw with rfl | rfl <;> norm_num
    rw [hw2, sub_self, zero_add, div_le_one (sq_pos_of_pos hB)]
    have hm2 : |m| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg m]
    simpa [sq_abs] using hm2
  · have hsub : w * m - 1 = 0 := sub_eq_zero.mpr heq
    rw [hsub, relu_eq_zero_of_nonpos le_rfl, Real.sign_zero]
    have hm1 : |m| = 1 := by
      rcases hw with rfl | rfl
      · have hm' : m = 1 := by linarith
        rw [hm']; norm_num
      · have hm' : m = -1 := by linarith
        rw [hm']; norm_num
    have hB1 : 1 ≤ B := by linarith
    have hB2 : 1 ≤ B ^ 2 := by nlinarith
    have hdiv : (1 / 4 : ℝ) / B ^ 2 ≤ 1 / 4 := div_le_self (by norm_num) hB2
    rcases hw with rfl | rfl
    · have hm' : m = 1 := by linarith
      rw [hm']
      have hsimp : (1 - (1 - 1 * (0 + 1 / 2 * 0 + 1 / 2)) ^ 2) +
          (1 - 1 * (0 + 1 / 2 * 0 + 1 / 2)) ^ 2 / B ^ 2 = 3 / 4 + (1 / 4) / B ^ 2 := by ring
      linarith
    · have hm' : m = -1 := by linarith
      rw [hm']
      have hsimp : (1 - (-1 - -1 * (0 + 1 / 2 * 0 + 1 / 2)) ^ 2) +
          (-1 - -1 * (0 + 1 / 2 * 0 + 1 / 2)) ^ 2 / B ^ 2 = 3 / 4 + (1 / 4) / B ^ 2 := by ring
      linarith
  · have hsub : 0 < w * m - 1 := sub_pos.mpr hgt
    rw [relu_eq_of_nonneg hsub.le, Real.sign_of_pos hsub]
    have hq : w * (w * m - 1 + 1 / 2 * 1 + 1 / 2) = m := by rcases hw with rfl | rfl <;> ring
    rw [hq, sub_self, zero_pow two_ne_zero, zero_div, add_zero]
    nlinarith [sq_nonneg (w - m)]

/-! ### Measurability and algebraic identities for Algorithm 3 -/

/-- `boolQuantizerCoord` is jointly Borel measurable. -/
@[fun_prop]
lemma measurable_boolQuantizerCoord :
    Measurable (fun p : ℝ × ℝ ↦ boolQuantizerCoord p.1 p.2) := by
  unfold boolQuantizerCoord
  have hmul : Measurable (fun p : ℝ × ℝ ↦ p.2 * p.1 - 1) :=
    (measurable_snd.mul measurable_fst).sub measurable_const
  exact measurable_snd.mul
    (((measurable_relu.comp hmul).add
      (measurable_const.mul (measurable_binarySign.comp hmul))).add measurable_const)

/-- `boolQuantizer` is jointly Borel measurable on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
@[fun_prop]
lemma measurable_boolQuantizer {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      boolQuantizer p.1 p.2) := by
  have hpi : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin d ↦ boolQuantizerCoord (p.1 i) (p.2 i)) := by
    refine Measurable.of_eval fun i ↦ ?_
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i) :=
      (EuclideanSpace.proj i).continuous.measurable.comp measurable_fst
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 i) :=
      (EuclideanSpace.proj i).continuous.measurable.comp measurable_snd
    exact measurable_boolQuantizerCoord.comp (h1.prodMk h2)
  exact (WithLp.measurable_toLp 2 _).comp hpi

/-- Strong measurability of the accumulator `m_t = η g_t + e_t`. -/
lemma stronglyMeasurable_accumulator {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {η : ℝ}
    {e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (he : StronglyMeasurable[m] (e t)) (hg : StronglyMeasurable[m] (g t)) :
    StronglyMeasurable[m] (accumulator η e g t) :=
  (hg.const_smul η).add he

/-- Strong measurability of `Δ_t = boolQuantizer(m_t, w_t)`. -/
lemma stronglyMeasurable_quantizedUpdate_bool {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {η : ℝ} {e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hw : StronglyMeasurable[m] (w t)) (he : StronglyMeasurable[m] (e t))
    (hg : StronglyMeasurable[m] (g t)) :
    StronglyMeasurable[m] (quantizedUpdate boolQuantizer η e g w t) := by
  have hm : Measurable[m] (accumulator η e g t) := (stronglyMeasurable_accumulator he hg).measurable
  have hpair : Measurable[m] (fun ω ↦ (accumulator η e g t ω, w t ω)) := hm.prodMk hw.measurable
  exact (measurable_boolQuantizer.comp hpair).stronglyMeasurable

/-- Strong measurability of `u_t = w_t - boolQuantizer(m_t, w_t)`. -/
lemma stronglyMeasurable_preQuantWeight_bool {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {η : ℝ} {e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hw : StronglyMeasurable[m] (w t)) (he : StronglyMeasurable[m] (e t))
    (hg : StronglyMeasurable[m] (g t)) :
    StronglyMeasurable[m] (preQuantWeight boolQuantizer η e g w t) :=
  hw.sub (stronglyMeasurable_quantizedUpdate_bool hw he hg)

/-- Strong measurability of the virtual iterate `x_t = w_t - e_t`. -/
lemma stronglyMeasurable_virtualIterate {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {w e : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hw : StronglyMeasurable[m] (w t)) (he : StronglyMeasurable[m] (e t)) :
    StronglyMeasurable[m] (virtualIterate w e t) :=
  hw.sub he

/-- Strong measurability of the quantization error `h_t = w_{t+1} - u_t`. -/
lemma stronglyMeasurable_quantError {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {η : ℝ} {e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hw : StronglyMeasurable[m] (w (t + 1)))
    (hu : StronglyMeasurable[m] (preQuantWeight Q₁ η e g w t)) :
    StronglyMeasurable[m] (quantError Q₁ η e g w t) :=
  hw.sub hu

/-- Exact virtual-iterate step identity (`main.tex:367-380`):
if `e_{t+1} = m_t - Δ_t` with `m_t = η g_t + e_t`, then
`x_{t+1} - x_t = h_t - η g_t`. -/
theorem virtualIterate_sub_eq {d : ℕ} {Ω : Type*}
    {Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {η : ℝ} {e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ} {ω : Ω}
    (he : e (t + 1) ω = accumulator η e g t ω - quantizedUpdate Q₁ η e g w t ω) :
    virtualIterate w e (t + 1) ω - virtualIterate w e t ω =
      quantError Q₁ η e g w t ω - η • g t ω := by
  simp only [virtualIterate, quantError, preQuantWeight, accumulator, he]
  abel

/-- Pointwise evaluation of `accumulator`. -/
lemma accumulator_eq {d : ℕ} {Ω : Type*} (η : ℝ)
    (e g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    accumulator η e g t ω = η • g t ω + e t ω := by
  rfl

/-- Pointwise evaluation of `quantizedUpdate`. -/
lemma quantizedUpdate_eq {d : ℕ} {Ω : Type*}
    (Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    quantizedUpdate Q₁ η e g w t ω = Q₁ (accumulator η e g t ω) (w t ω) := by
  rfl

/-- Pointwise evaluation of `preQuantWeight`. -/
lemma preQuantWeight_eq {d : ℕ} {Ω : Type*}
    (Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    preQuantWeight Q₁ η e g w t ω = w t ω - quantizedUpdate Q₁ η e g w t ω := by
  rfl

/-- Pointwise evaluation of `quantError`. -/
lemma quantError_eq {d : ℕ} {Ω : Type*}
    (Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (e g w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    quantError Q₁ η e g w t ω = w (t + 1) ω - preQuantWeight Q₁ η e g w t ω := by
  rfl

/-- Pointwise evaluation of `virtualIterate`. -/
lemma virtualIterate_eq {d : ℕ} {Ω : Type*}
    (w e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    virtualIterate w e t ω = w t ω - e t ω := by
  rfl

/-- Coordinatewise bound `‖boolQuantizer m w‖ ≤ ‖m‖` for Boolean weights `w`. -/
lemma norm_boolQuantizer_le {d : ℕ} {m w : EuclideanSpace ℝ (Fin d)} (hw : IsBooleanVec w) :
    ‖boolQuantizer m w‖ ≤ ‖m‖ := by
  have hsq : ‖boolQuantizer m w‖ ^ 2 ≤ ‖m‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, boolQuantizer_apply]
    have h := abs_boolQuantizerCoord_le (m := m i) (hw i)
    nlinarith [abs_nonneg (boolQuantizerCoord (m i) (w i))]
  nlinarith [norm_nonneg (boolQuantizer m w), norm_nonneg m]

/-- Coordinatewise bound `‖m - boolQuantizer m w‖ ≤ ‖m‖` for Boolean weights `w`. -/
lemma norm_sub_boolQuantizer_le {d : ℕ} {m w : EuclideanSpace ℝ (Fin d)} (hw : IsBooleanVec w) :
    ‖m - boolQuantizer m w‖ ≤ ‖m‖ := by
  have hsq : ‖m - boolQuantizer m w‖ ^ 2 ≤ ‖m‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, PiLp.sub_apply, boolQuantizer_apply]
    have h := abs_sub_boolQuantizerCoord_le (m := m i) (hw i)
    nlinarith [abs_nonneg (m i - boolQuantizerCoord (m i) (w i))]
  nlinarith [norm_nonneg (m - boolQuantizer m w), norm_nonneg m]

/-- If every coordinate of `m` satisfies `|m i| < 1` and `w` is Boolean, then
`boolQuantizer m w = 0`. -/
lemma boolQuantizer_eq_zero_of_abs_lt_one {d : ℕ} {m w : EuclideanSpace ℝ (Fin d)}
    (hw : IsBooleanVec w) (hm : ∀ i, |m i| < 1) :
    boolQuantizer m w = 0 := by
  ext i
  rw [boolQuantizer_apply, PiLp.zero_apply]
  refine boolQuantizerCoord_eq_zero_of_mul_le_one ?_
  have h1 : w i * m i ≤ |w i * m i| := le_abs_self _
  rw [abs_mul, hw.abs_eq_one i, one_mul] at h1
  linarith [hm i]

/-- Bound on `‖v‖` from a uniform coordinatewise bound `|v i| ≤ B`. -/
lemma norm_le_sqrt_dim_mul_of_abs_le {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i, |v i| ≤ B) :
    ‖v‖ ≤ Real.sqrt d * B := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt d * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.norm_eq_abs]
        nlinarith [hv i, abs_nonneg (v i)]
      _ = (d : ℝ) * B ^ 2 := by simp
  nlinarith [norm_nonneg v, mul_nonneg (Real.sqrt_nonneg d) hB]

end Papers.arxiv_2401_16418

end
