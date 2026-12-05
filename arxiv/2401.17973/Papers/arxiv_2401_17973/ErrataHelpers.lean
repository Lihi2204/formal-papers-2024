module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.CircuitsAndMooreBoxes

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Interval and Order-2 Taylor-Model Helpers for Errata Counterexamples

Provides `rationalExactModel` box-arithmetic identities, `complexBoxNorm` estimates, and the
order-2 Taylor-model evaluator (`erratumOrder2KBox`, `erratumTangentVel`, `erratumPredictorMid`)
used by the concrete counterexamples to compiled-source discrepancies in `arXiv:2401.17973v1`.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section RationalExactHelpers

/-- Definitional expansion of `unitComplexBox` into unit real and imaginary intervals. -/
theorem unitComplexBox_eq :
    unitComplexBox = ⟨RealInterval.unitInterval, RealInterval.unitInterval⟩ := rfl

/-- In `rationalExactModel`, `boxSub` coincides with exact real interval subtraction. -/
theorem rat_boxSub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I J : RealInterval) :
    rationalExactModel.boxSub u hu0 hu1 I J = I.sub J := by
  rw [AdaptiveIntervalModel.boxSub_def, rationalExactModel_boxAdd]
  ext <;> simp [sub_eq_add_neg]

/-- In `rationalExactModel`, `boxCAdd` coincides with exact complex rectangular addition. -/
theorem rat_boxCAdd {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    rationalExactModel.boxCAdd u hu0 hu1 Z W = Z.add W := by ext <;> simp

/-- In `rationalExactModel`, `boxCSub` coincides with exact complex rectangular subtraction. -/
theorem rat_boxCSub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    rationalExactModel.boxCSub u hu0 hu1 Z W = Z.sub W := by
  ext <;> simp [rat_boxSub hu0 hu1]

/-- In `rationalExactModel`, `boxCMul` coincides with exact complex multiplication. -/
theorem rat_boxCMul {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (Z W : ComplexRectInterval) :
    rationalExactModel.boxCMul u hu0 hu1 Z W = Z.mul W := by
  ext <;> simp [rat_boxSub hu0 hu1]

/-- In `rationalExactModel`, `boxSmulRealInterval` coincides with `ComplexRectInterval.smulReal`. -/
theorem rat_boxSmulRealInterval {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) (Z : ComplexRectInterval) :
    rationalExactModel.boxSmulRealInterval u hu0 hu1 I Z = ComplexRectInterval.smulReal I Z := by
  ext <;> simp

/-- Product of two real singleton intervals is the singleton of their product. -/
theorem real_singleton_mul_singleton (a b : ℝ) :
    (RealInterval.singleton a).mul (RealInterval.singleton b) =
      RealInterval.singleton (a * b) := by
  ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi]

/-- Sum of two complex singleton rectangles is the singleton of their sum. -/
theorem singleton_add_singleton (a b : ℂ) :
    (ComplexRectInterval.singleton a).add (ComplexRectInterval.singleton b) =
      ComplexRectInterval.singleton (a + b) := by ext <;> simp

/-- Difference of two complex singleton rectangles is the singleton of their difference. -/
theorem singleton_sub_singleton (a b : ℂ) :
    (ComplexRectInterval.singleton a).sub (ComplexRectInterval.singleton b) =
      ComplexRectInterval.singleton (a - b) := by ext <;> simp

/-- Product of two complex singleton rectangles is the singleton of their product. -/
theorem singleton_mul_singleton (a b : ℂ) :
    (ComplexRectInterval.singleton a).mul (ComplexRectInterval.singleton b) =
      ComplexRectInterval.singleton (a * b) := by
  ext <;> simp [real_singleton_mul_singleton, Complex.mul_re, Complex.mul_im]

/-- Negation of a complex singleton rectangle is the singleton of `-z`. -/
theorem cbox_neg_singleton (z : ℂ) :
    (ComplexRectInterval.singleton z).neg = ComplexRectInterval.singleton (-z) := by
  ext <;> simp

/-- In `rationalExactModel`, `boxCMid` of a complex singleton rectangle `z` is `z`. -/
theorem rat_boxCMid_singleton {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (z : ℂ) :
    rationalExactModel.boxCMid u hu0 hu1 (ComplexRectInterval.singleton z) = z := by
  apply Complex.ext <;> simp

private lemma real_zero_mul (I : RealInterval) :
    (RealInterval.singleton 0).mul I = RealInterval.singleton 0 := by
  ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi]

private lemma real_mul_zero (I : RealInterval) :
    I.mul (RealInterval.singleton 0) = RealInterval.singleton 0 := by
  ext <;> simp [RealInterval.mul_lo, RealInterval.mul_hi]

/-- Left multiplication by `singleton 1` on `ComplexRectInterval` is the identity. -/
theorem singleton_one_mul (Z : ComplexRectInterval) :
    (ComplexRectInterval.singleton 1).mul Z = Z := by
  have h1 (I : RealInterval) : (RealInterval.singleton 1).mul I = I := by
    ext <;> [rw [RealInterval.mul_lo]; rw [RealInterval.mul_hi]] <;>
      simp [min_eq_left I.le, max_eq_right I.le]
  ext <;> simp [real_zero_mul, h1]

/-- Right multiplication by `singleton 1` on `ComplexRectInterval` is the identity. -/
theorem mul_singleton_one (Z : ComplexRectInterval) :
    Z.mul (ComplexRectInterval.singleton 1) = Z := by
  have h1 (I : RealInterval) : I.mul (RealInterval.singleton 1) = I := by
    ext <;> [rw [RealInterval.mul_lo]; rw [RealInterval.mul_hi]] <;>
      simp [min_eq_left I.le, max_eq_right I.le]
  ext <;> simp [real_mul_zero, h1]

/-- Left multiplication by `singleton 0` on `ComplexRectInterval` yields `singleton 0`. -/
theorem singleton_zero_mul (Z : ComplexRectInterval) :
    (ComplexRectInterval.singleton 0).mul Z = ComplexRectInterval.singleton 0 := by
  ext <;> simp [real_zero_mul]

/-- Right multiplication by `singleton 0` on `ComplexRectInterval` yields `singleton 0`. -/
theorem mul_singleton_zero (Z : ComplexRectInterval) :
    Z.mul (ComplexRectInterval.singleton 0) = ComplexRectInterval.singleton 0 := by
  ext <;> simp [real_mul_zero]

/-- Real-interval scalar multiplication of `singleton 0` yields `singleton 0`. -/
theorem smulReal_singleton_zero (I : RealInterval) :
    ComplexRectInterval.smulReal I (ComplexRectInterval.singleton 0) =
      ComplexRectInterval.singleton 0 := by
  ext <;> simp [real_mul_zero]

/-- Left addition with `singleton 0` on `ComplexRectInterval` is the identity. -/
theorem singleton_zero_add (Z : ComplexRectInterval) :
    (ComplexRectInterval.singleton 0).add Z = Z := by ext <;> simp

/-- Right addition with `singleton 0` on `ComplexRectInterval` is the identity. -/
theorem add_singleton_zero (Z : ComplexRectInterval) :
    Z.add (ComplexRectInterval.singleton 0) = Z := by ext <;> simp

/-- In `rationalExactModel`, `boxCSum` over `Fin 1` evaluates to `f 0`. -/
theorem rat_boxCSum_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (f : Fin 1 → ComplexRectInterval) :
    rationalExactModel.boxCSum u hu0 hu1 1 f = f 0 := by
  change Fin.foldl 1 (fun acc j ↦ rationalExactModel.boxCAdd u hu0 hu1 acc (f j))
    (ComplexRectInterval.singleton 0) = f 0
  rw [Fin.foldl_succ_last, Fin.foldl_zero, rat_boxCAdd hu0 hu1]
  exact singleton_zero_add (f 0)

/-- In `rationalExactModel`, `1 × 1` box matrix-vector product evaluates to `(M 0 0).mul (X 0)`. -/
theorem rat_boxMatMulVec_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (M : Matrix (Fin 1) (Fin 1) ComplexRectInterval) (X : Fin 1 → ComplexRectInterval) :
    rationalExactModel.boxMatMulVec u hu0 hu1 M X 0 = (M 0 0).mul (X 0) := by
  rw [AdaptiveIntervalModel.boxMatMulVec_apply, rat_boxCSum_one hu0 hu1, rat_boxCMul hu0 hu1]

/-- In `rationalExactModel`, `1 × 1` box matrix product evaluates to `(M₁ 0 0).mul (M₂ 0 0)`. -/
theorem rat_boxMatMul_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (M₁ M₂ : Matrix (Fin 1) (Fin 1) ComplexRectInterval) :
    rationalExactModel.boxMatMul u hu0 hu1 M₁ M₂ 0 0 = (M₁ 0 0).mul (M₂ 0 0) := by
  rw [AdaptiveIntervalModel.boxMatMul_apply, rat_boxCSum_one hu0 hu1, rat_boxCMul hu0 hu1]

/-- Explicit endpoints of `centeredUnitVecBox` in 1D under `rationalExactModel`. -/
theorem rat_centeredUnitVecBox_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (x : Fin 1 → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    centeredUnitVecBox rationalExactModel u hu0 hu1 x r 0 =
      ⟨⟨(x 0).re - r, (x 0).re + r, by linarith⟩,
       ⟨(x 0).im - r, (x 0).im + r, by linarith⟩⟩ := by
  change rationalExactModel.boxCAdd u hu0 hu1 (ComplexRectInterval.singleton (x 0))
    (rationalExactModel.boxSmulRealInterval u hu0 hu1 (RealInterval.singleton r)
      unitComplexBox) = _
  rw [rat_boxCAdd hu0 hu1, rat_boxSmulRealInterval hu0 hu1]
  have hmul : (RealInterval.singleton r).mul RealInterval.unitInterval = ⟨-r, r, by linarith⟩ := by
    ext
    · rw [RealInterval.mul_lo]; simp [mul_neg, min_eq_left (by linarith : -r ≤ r)]
    · rw [RealInterval.mul_hi]; simp [mul_neg, max_eq_right (by linarith : -r ≤ r)]
  ext <;> simp [unitComplexBox_eq, hmul, sub_eq_add_neg]

/-- Explicit 1D formula for `algoMBox` at rational radius `q > 0` under `rationalExactModel`. -/
theorem rat_algoMBox_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (bf : (Fin 1 → ComplexRectInterval) → Fin 1 → ComplexRectInterval)
    (bdf : (Fin 1 → ComplexRectInterval) → Matrix (Fin 1) (Fin 1) ComplexRectInterval)
    (x : Fin 1 → ℂ) {q : ℚ} (hq : 0 < (q : ℝ)) (A : Matrix (Fin 1) (Fin 1) ℂ) :
    algoMBox rationalExactModel u hu0 hu1 bf bdf x (q : ℝ) A 0 =
      (ComplexRectInterval.smulReal (RealInterval.singleton (q : ℝ)⁻¹)
        ((ComplexRectInterval.singleton (A 0 0)).mul (bf (singletonVecBox x) 0))).neg.add
      (((ComplexRectInterval.singleton 1).sub
        ((ComplexRectInterval.singleton (A 0 0)).mul
          (bdf (centeredUnitVecBox rationalExactModel u hu0 hu1 x (q : ℝ)) 0 0))).mul
        unitComplexBox) := by
  rw [algoMBox_def, AdaptiveIntervalModel.boxVecAdd_apply, rat_boxCAdd hu0 hu1,
    AdaptiveIntervalModel.boxVecNeg_apply, boxVecSmulReal_apply,
    rationalExactModel_boxInvPos_rat u hu0 hu1 hq, rat_boxSmulRealInterval hu0 hu1,
    rat_boxMatMulVec_one hu0 hu1, singletonMatBox_apply,
    rat_boxMatMulVec_one hu0 hu1, boxMatSub_apply, rat_boxCSub hu0 hu1,
    idMatBox_apply, Matrix.one_apply_eq, rat_boxMatMul_one hu0 hu1, singletonMatBox_apply]
  rfl

/-- In dimension 1, `vecBoxNorm X` equals `complexBoxNorm (X 0)`. -/
theorem vecBoxNorm_fin1 (X : Fin 1 → ComplexRectInterval) :
    vecBoxNorm X = complexBoxNorm (X 0) := by
  rw [vecBoxNorm_def]
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (complexBoxNorm_nonneg (X 0))]
    intro i; rw [Subsingleton.elim i 0]; exact (Real.norm_of_nonneg (complexBoxNorm_nonneg _)).le
  · simpa [Real.norm_of_nonneg (complexBoxNorm_nonneg (X 0))] using
      norm_le_pi_norm (fun i : Fin 1 ↦ complexBoxNorm (X i)) 0

/-- In dimension 1, `realInfNorm z` equals `max |(z 0).re| |(z 0).im|`. -/
theorem realInfNorm_fin1 (z : Fin 1 → ℂ) : realInfNorm z = max |(z 0).re| |(z 0).im| := by
  refine le_antisymm ?_ ?_
  · rw [realInfNorm_le_iff (le_max_of_le_left (abs_nonneg _))]
    intro i; rw [Subsingleton.elim i 0]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  · exact max_le (abs_re_le_realInfNorm z 0) (abs_im_le_realInfNorm z 0)

/-- Box norm of a complex singleton rectangle equals `max |z.re| |z.im|`. -/
theorem erratum_complexBoxNorm_singleton (z : ℂ) :
    complexBoxNorm (ComplexRectInterval.singleton z) = max |z.re| |z.im| := by
  rw [complexBoxNorm_def, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
    RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs]
  simp only [RealInterval.singleton_lo, RealInterval.singleton_hi, max_self]

/-- Triangle inequality for `(I.add J).abs.hi`. -/
theorem real_abs_hi_add_le (I J : RealInterval) : (I.add J).abs.hi ≤ I.abs.hi + J.abs.hi := by
  rw [RealInterval.abs_hi_eq_max_abs, RealInterval.add_lo, RealInterval.add_hi]
  exact max_le
    ((abs_add_le _ _).trans
      (add_le_add (RealInterval.abs_le_of_mem I.mem_lo) (RealInterval.abs_le_of_mem J.mem_lo)))
    ((abs_add_le _ _).trans
      (add_le_add (RealInterval.abs_le_of_mem I.mem_hi) (RealInterval.abs_le_of_mem J.mem_hi)))

/-- Triangle inequality for `(I.sub J).abs.hi`. -/
theorem real_abs_hi_sub_le (I J : RealInterval) : (I.sub J).abs.hi ≤ I.abs.hi + J.abs.hi := by
  rw [RealInterval.abs_hi_eq_max_abs, RealInterval.sub_lo, RealInterval.sub_hi]
  exact max_le
    ((abs_sub _ _).trans
      (add_le_add (RealInterval.abs_le_of_mem I.mem_lo) (RealInterval.abs_le_of_mem J.mem_hi)))
    ((abs_sub _ _).trans
      (add_le_add (RealInterval.abs_le_of_mem I.mem_hi) (RealInterval.abs_le_of_mem J.mem_lo)))

/-- Submultiplicativity for `(I.mul J).abs.hi`. -/
theorem real_abs_hi_mul_le (I J : RealInterval) : (I.mul J).abs.hi ≤ I.abs.hi * J.abs.hi := by
  rw [RealInterval.abs_hi_eq_max_abs, RealInterval.mul_lo, RealInterval.mul_hi]
  have hM₁ : 0 ≤ I.abs.hi := le_trans I.abs_lo_nonneg I.abs.le
  have hbnd {a b : ℝ} (ha : I.mem a) (hb : J.mem b) : |a * b| ≤ I.abs.hi * J.abs.hi := by
    rw [abs_mul]; exact mul_le_mul (RealInterval.abs_le_of_mem ha) (RealInterval.abs_le_of_mem hb)
      (abs_nonneg _) hM₁
  have h1 := hbnd I.mem_lo J.mem_lo; have h2 := hbnd I.mem_lo J.mem_hi
  have h3 := hbnd I.mem_hi J.mem_lo; have h4 := hbnd I.mem_hi J.mem_hi
  have hmin : -(I.abs.hi * J.abs.hi) ≤
      Min.min (Min.min (I.lo * J.lo) (I.lo * J.hi)) (Min.min (I.hi * J.lo) (I.hi * J.hi)) :=
    le_min (le_min (neg_le_of_abs_le h1) (neg_le_of_abs_le h2))
      (le_min (neg_le_of_abs_le h3) (neg_le_of_abs_le h4))
  have hmax : Max.max (Max.max (I.lo * J.lo) (I.lo * J.hi))
      (Max.max (I.hi * J.lo) (I.hi * J.hi)) ≤ I.abs.hi * J.abs.hi :=
    max_le (max_le ((le_abs_self _).trans h1) ((le_abs_self _).trans h2))
      (max_le ((le_abs_self _).trans h3) ((le_abs_self _).trans h4))
  exact max_le (abs_le.mpr ⟨hmin, (I.mul J).le.trans hmax⟩)
    (abs_le.mpr ⟨hmin.trans (I.mul J).le, hmax⟩)

/-- Triangle inequality for `complexBoxNorm (Z.add W)`. -/
theorem complexBoxNorm_add_le (Z W : ComplexRectInterval) :
    complexBoxNorm (Z.add W) ≤ complexBoxNorm Z + complexBoxNorm W := by
  rw [complexBoxNorm_def, ComplexRectInterval.add_re, ComplexRectInterval.add_im]
  exact max_le ((real_abs_hi_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((real_abs_hi_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Triangle inequality for `complexBoxNorm (Z.sub W)`. -/
theorem complexBoxNorm_sub_le (Z W : ComplexRectInterval) :
    complexBoxNorm (Z.sub W) ≤ complexBoxNorm Z + complexBoxNorm W := by
  rw [complexBoxNorm_def, ComplexRectInterval.sub_re, ComplexRectInterval.sub_im]
  exact max_le ((real_abs_hi_sub_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((real_abs_hi_sub_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Negation preserves `complexBoxNorm`. -/
theorem complexBoxNorm_neg (Z : ComplexRectInterval) :
    complexBoxNorm Z.neg = complexBoxNorm Z := by
  rw [complexBoxNorm_def, complexBoxNorm_def, ComplexRectInterval.neg_re,
    ComplexRectInterval.neg_im, RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs,
    RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs]
  simp only [RealInterval.neg_lo, RealInterval.neg_hi, abs_neg, max_comm]

/-- Product bound `complexBoxNorm (Z.mul W) ≤ 2 * (complexBoxNorm Z * complexBoxNorm W)`. -/
theorem complexBoxNorm_mul_le (Z W : ComplexRectInterval) :
    complexBoxNorm (Z.mul W) ≤ 2 * (complexBoxNorm Z * complexBoxNorm W) := by
  have hZ := complexBoxNorm_nonneg Z
  have hr : Z.re.abs.hi ≤ complexBoxNorm Z := le_max_left _ _
  have hi : Z.im.abs.hi ≤ complexBoxNorm Z := le_max_right _ _
  have wr : W.re.abs.hi ≤ complexBoxNorm W := le_max_left _ _
  have wi : W.im.abs.hi ≤ complexBoxNorm W := le_max_right _ _
  have hmul {I J : RealInterval} (hI : I.abs.hi ≤ complexBoxNorm Z)
      (hJ : J.abs.hi ≤ complexBoxNorm W) :
      (I.mul J).abs.hi ≤ complexBoxNorm Z * complexBoxNorm W :=
    (real_abs_hi_mul_le I J).trans
      (mul_le_mul hI hJ (le_trans J.abs_lo_nonneg J.abs.le) hZ)
  rw [complexBoxNorm_def, ComplexRectInterval.mul_re, ComplexRectInterval.mul_im]
  exact max_le ((real_abs_hi_sub_le _ _).trans (by linarith [hmul hr wr, hmul hi wi]))
    ((real_abs_hi_add_le _ _).trans (by linarith [hmul hr wi, hmul hi wr]))

/-- Monotonicity wrapper for `complexBoxNorm_mul_le` from upper bounds `a, b`. -/
theorem complexBoxNorm_mul_le_of_le {Z W : ComplexRectInterval} {a b : ℝ}
    (hZ : complexBoxNorm Z ≤ a) (hW : complexBoxNorm W ≤ b) :
    complexBoxNorm (Z.mul W) ≤ 2 * (a * b) :=
  (complexBoxNorm_mul_le Z W).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul hZ hW (complexBoxNorm_nonneg W) ((complexBoxNorm_nonneg Z).trans hZ))
      (by norm_num))

/-- Box norm of `unitComplexBox` equals `1`. -/
theorem complexBoxNorm_unitComplexBox : complexBoxNorm unitComplexBox = 1 := by
  rw [unitComplexBox_eq, complexBoxNorm_def, RealInterval.abs_hi_eq_max_abs]
  simp [RealInterval.unitInterval_lo, RealInterval.unitInterval_hi]

/-- Box norm of multiplying `Z` by a nonnegative real singleton `(c : ℂ)`. -/
theorem complexBoxNorm_ofReal_mul_le {c : ℝ} (hc : 0 ≤ c) (Z : ComplexRectInterval) :
    complexBoxNorm ((ComplexRectInterval.singleton (c : ℂ)).mul Z) ≤ c * complexBoxNorm Z := by
  have hmulc (I : RealInterval) : ((RealInterval.singleton c).mul I).abs.hi ≤ c * I.abs.hi :=
    (real_abs_hi_mul_le _ _).trans (by rw [RealInterval.abs_hi_eq_max_abs]; simp [abs_of_nonneg hc])
  have hsub0 (I : RealInterval) : I.sub (RealInterval.singleton 0) = I := by ext <;> simp
  have hadd0 (I : RealInterval) : I.add (RealInterval.singleton 0) = I := by ext <;> simp
  rw [complexBoxNorm_def, ComplexRectInterval.mul_re, ComplexRectInterval.mul_im,
    ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im, Complex.ofReal_re,
    Complex.ofReal_im, real_zero_mul, real_zero_mul, hsub0, hadd0]
  exact max_le ((hmulc Z.re).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
    ((hmulc Z.im).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hc))

/-- Box norm of `smulReal (RealInterval.singleton a) Z` for `0 ≤ a`. -/
theorem complexBoxNorm_smulReal_singleton {a : ℝ} (ha : 0 ≤ a) (Z : ComplexRectInterval) :
    complexBoxNorm (ComplexRectInterval.smulReal (RealInterval.singleton a) Z) ≤
      a * complexBoxNorm Z := by
  have hmulc (I : RealInterval) : ((RealInterval.singleton a).mul I).abs.hi ≤ a * I.abs.hi :=
    (real_abs_hi_mul_le _ _).trans (by rw [RealInterval.abs_hi_eq_max_abs]; simp [abs_of_nonneg ha])
  rw [complexBoxNorm_def, ComplexRectInterval.smulReal_re, ComplexRectInterval.smulReal_im]
  exact max_le ((hmulc Z.re).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) ha))
    ((hmulc Z.im).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) ha))

/-- Distributivity identity for `1 - c * (1 + W)` with `0 ≤ c` in exact complex intervals. -/
theorem singleton_one_sub_ofReal_mul_one_add {c : ℝ} (hc : 0 ≤ c) (W : ComplexRectInterval) :
    (ComplexRectInterval.singleton 1).sub
        ((ComplexRectInterval.singleton (c : ℂ)).mul ((ComplexRectInterval.singleton 1).add W)) =
      (ComplexRectInterval.singleton ((1 - c : ℝ) : ℂ)).sub
        ((ComplexRectInterval.singleton (c : ℂ)).mul W) := by
  have hlo (I : RealInterval) : ((RealInterval.singleton c).mul I).lo = c * I.lo := by
    rw [RealInterval.mul_lo]; simp [min_eq_left (mul_le_mul_of_nonneg_left I.le hc)]
  have hhi (I : RealInterval) : ((RealInterval.singleton c).mul I).hi = c * I.hi := by
    rw [RealInterval.mul_hi]; simp [max_eq_right (mul_le_mul_of_nonneg_left I.le hc)]
  ext <;> simp [real_zero_mul, hlo, hhi] <;> ring

end RationalExactHelpers

section Order2TaylorModelHelpers

/-- Constant order-2 Taylor model with constant box `Z` and zero higher-order terms. -/
@[expose] def tmConst (Z : ComplexRectInterval) (k : Fin 4) : ComplexRectInterval :=
  if k.1 = 0 then Z else ComplexRectInterval.singleton 0

/-- Affine order-2 Taylor model `c₀ + c₁ η` with zero quadratic/remainder terms. -/
@[expose] def tmAffine (c₀ c₁ : ComplexRectInterval) (k : Fin 4) : ComplexRectInterval :=
  if k.1 = 0 then c₀ else if k.1 = 1 then c₁ else ComplexRectInterval.singleton 0

/-- Addition of order-2 Taylor models in `mInt`. -/
@[expose] def tmAdd {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (P Q : Fin 4 → ComplexRectInterval) : Fin 4 → ComplexRectInterval :=
  fun k ↦ mInt.boxCAdd u hu0 hu1 (P k) (Q k)

/-- Subtraction of order-2 Taylor models in `mInt`. -/
@[expose] def tmSub {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (P Q : Fin 4 → ComplexRectInterval) : Fin 4 → ComplexRectInterval :=
  fun k ↦ mInt.boxCSub u hu0 hu1 (P k) (Q k)

/-- Negation of an order-2 Taylor model. -/
@[expose] def tmNeg (P : Fin 4 → ComplexRectInterval) : Fin 4 → ComplexRectInterval :=
  fun k ↦ (P k).neg

/-- Real-interval scalar multiplication on an order-2 Taylor model. -/
@[expose] def tmSmulReal {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) (P : Fin 4 → ComplexRectInterval) :
    Fin 4 → ComplexRectInterval :=
  fun k ↦ mInt.boxSmulRealInterval u hu0 hu1 I (P k)

/-- Order-2 Taylor-model multiplication with degree reduction onto domain `I`. -/
@[expose] def tmMul {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) (P Q : Fin 4 → ComplexRectInterval) :
    Fin 4 → ComplexRectInterval :=
  let add := mInt.boxCAdd u hu0 hu1; let mul := mInt.boxCMul u hu0 hu1
  let smul := mInt.boxSmulRealInterval u hu0 hu1 I
  let d₀ := mul (P 0) (Q 0); let d₁ := add (mul (P 0) (Q 1)) (mul (P 1) (Q 0))
  let d₂ := add (add (mul (P 0) (Q 2)) (mul (P 1) (Q 1))) (mul (P 2) (Q 0))
  let d₃ := add (add (add (mul (P 0) (Q 3)) (mul (P 1) (Q 2))) (mul (P 2) (Q 1)))
    (mul (P 3) (Q 0))
  let d₄ := add (add (mul (P 1) (Q 3)) (mul (P 2) (Q 2))) (mul (P 3) (Q 1))
  let d₅ := add (mul (P 2) (Q 3)) (mul (P 3) (Q 2)); let d₆ := mul (P 3) (Q 3)
  let s₅ := add d₅ (smul d₆); let s₄ := add d₄ (smul s₅); let c₃ := add d₃ (smul s₄)
  fun k ↦ if k.1 = 0 then d₀ else if k.1 = 1 then d₁ else if k.1 = 2 then d₂ else c₃

/-- Horner interval evaluation of an order-2 Taylor model over `J`. -/
@[expose] def tmEval {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (J : RealInterval) (P : Fin 4 → ComplexRectInterval) : ComplexRectInterval :=
  let add := mInt.boxCAdd u hu0 hu1
  let smul := mInt.boxSmulRealInterval u hu0 hu1 J
  add (P 0) (smul (add (P 1) (smul (add (P 2) (smul (P 3))))))

/-- Recursive node evaluation of an arithmetic circuit in order-2 Taylor-model arithmetic. -/
@[expose] def erratumEvalTMNodeAux {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (X : Fin n → Fin 4 → ComplexRectInterval) {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    Fin 4 → ComplexRectInterval :=
  match nodes ⟨k, hk⟩ with
  | .input v => X v
  | .const c => tmConst (ComplexRectInterval.singleton c)
  | .add a b => tmAdd mInt u hu0 hu1
      (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
      (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk))
  | .mul a b => tmMul mInt u hu0 hu1 I
      (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
      (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk))
termination_by k
decreasing_by all_goals exact Fin.isLt _

/-- Unfolding recurrence for `erratumEvalTMNodeAux`. -/
theorem erratumEvalTMNodeAux_eq {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (X : Fin n → Fin 4 → ComplexRectInterval) {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes k hk =
      match nodes ⟨k, hk⟩ with
      | .input v => X v
      | .const c => tmConst (ComplexRectInterval.singleton c)
      | .add a b => tmAdd mInt u hu0 hu1
          (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
          (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk))
      | .mul a b => tmMul mInt u hu0 hu1 I
          (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
          (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk)) := by
  conv_lhs => unfold erratumEvalTMNodeAux

/-- Circuit evaluation in order-2 Taylor-model arithmetic. -/
@[expose] def erratumEvalCircuitTM {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (X : Fin n → Fin 4 → ComplexRectInterval) : Fin m → Fin 4 → ComplexRectInterval :=
  fun o ↦ erratumEvalTMNodeAux mInt u hu0 hu1 I X C.nodes (C.outputs o).1 (C.outputs o).2

/-- Coordinate evaluation of `erratumEvalCircuitTM`. -/
theorem erratumEvalCircuitTM_apply {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (X : Fin n → Fin 4 → ComplexRectInterval) (o : Fin m) :
    erratumEvalCircuitTM C mInt u hu0 hu1 I X o =
      erratumEvalTMNodeAux mInt u hu0 hu1 I X C.nodes (C.outputs o).1 (C.outputs o).2 := rfl

/-- Recursive forward-mode AD node evaluation in order-2 Taylor-model arithmetic. -/
@[expose] def erratumEvalJacTMNodeAux {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) (j : Fin n)
    (X : Fin n → Fin 4 → ComplexRectInterval) {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    Fin 4 → ComplexRectInterval :=
  match nodes ⟨k, hk⟩ with
  | .input v => tmConst (ComplexRectInterval.singleton (if v = j then 1 else 0))
  | .const _ => tmConst (ComplexRectInterval.singleton 0)
  | .add a b => tmAdd mInt u hu0 hu1
      (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes a.1 (Nat.lt_trans a.isLt hk))
      (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes b.1 (Nat.lt_trans b.isLt hk))
  | .mul a b => tmAdd mInt u hu0 hu1
      (tmMul mInt u hu0 hu1 I
        (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes a.1 (Nat.lt_trans a.isLt hk))
        (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk)))
      (tmMul mInt u hu0 hu1 I
        (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
        (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes b.1 (Nat.lt_trans b.isLt hk)))
termination_by k
decreasing_by all_goals exact Fin.isLt _

/-- Unfolding recurrence for `erratumEvalJacTMNodeAux`. -/
theorem erratumEvalJacTMNodeAux_eq {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) (j : Fin n)
    (X : Fin n → Fin 4 → ComplexRectInterval) {size : ℕ}
    (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes k hk =
      match nodes ⟨k, hk⟩ with
      | .input v => tmConst (ComplexRectInterval.singleton (if v = j then 1 else 0))
      | .const _ => tmConst (ComplexRectInterval.singleton 0)
      | .add a b => tmAdd mInt u hu0 hu1
          (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes a.1 (Nat.lt_trans a.isLt hk))
          (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes b.1 (Nat.lt_trans b.isLt hk))
      | .mul a b => tmAdd mInt u hu0 hu1
          (tmMul mInt u hu0 hu1 I
            (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes a.1 (Nat.lt_trans a.isLt hk))
            (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk)))
          (tmMul mInt u hu0 hu1 I
            (erratumEvalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
            (erratumEvalJacTMNodeAux mInt u hu0 hu1 I j X nodes b.1
              (Nat.lt_trans b.isLt hk))) := by
  conv_lhs => unfold erratumEvalJacTMNodeAux

/-- Deterministic fold sum of `n` order-2 Taylor models via `tmAdd`. -/
@[expose] def tmSum {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (n : ℕ) (f : Fin n → Fin 4 → ComplexRectInterval) :
    Fin 4 → ComplexRectInterval :=
  Fin.foldl n (fun acc j ↦ tmAdd mInt u hu0 hu1 acc (f j))
    (tmConst (ComplexRectInterval.singleton 0))

/-- Tangent velocity `v = mid(-A · □Ḟ_t(x))` in Algorithm 4
(`\label{algo:track:fast}`, `path-continuation.tex:1231`). -/
def erratumTangentVel {n : ℕ} (F : ArithCircuit (n + 1) n) {S : Set ℝ}
    (mInt : AdaptiveIntervalModel S) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ)
    (x : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℂ :=
  mInt.boxVecMid u hu0 hu1 (AdaptiveIntervalModel.boxVecNeg
    (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
      ((F.partialCircuit 0).evalBox mInt u hu0 hu1
        (singletonVecBox (Fin.cons (t : ℂ) x)))))

/-- Definitional expansion of `erratumTangentVel`. -/
theorem erratumTangentVel_def {n : ℕ} (F : ArithCircuit (n + 1) n) {S : Set ℝ}
    (mInt : AdaptiveIntervalModel S) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (t : ℝ)
    (x : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    erratumTangentVel F mInt u hu0 hu1 t x A =
      mInt.boxVecMid u hu0 hu1 (AdaptiveIntervalModel.boxVecNeg
        (mInt.boxMatMulVec u hu0 hu1 (singletonMatBox A)
          ((F.partialCircuit 0).evalBox mInt u hu0 hu1
            (singletonVecBox (Fin.cons (t : ℂ) x))))) := by rfl

/-- Midpoint predictor update `x ← mid(X(h)) = mid(x + h v)` in
Algorithm 4 (`\label{algo:track:fast}`, `path-continuation.tex:1243`). -/
def erratumPredictorMid {n : ℕ} {S : Set ℝ} (mInt : AdaptiveIntervalModel S) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (x v : Fin n → ℂ) (h : ℝ) : Fin n → ℂ :=
  mInt.boxVecMid u hu0 hu1 (mInt.boxVecAdd u hu0 hu1 (singletonVecBox x)
    (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton h) (singletonVecBox v)))

/-- Definitional expansion of `erratumPredictorMid`. -/
theorem erratumPredictorMid_def {n : ℕ} {S : Set ℝ} (mInt : AdaptiveIntervalModel S) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (x v : Fin n → ℂ) (h : ℝ) :
    erratumPredictorMid mInt u hu0 hu1 x v h =
      mInt.boxVecMid u hu0 hu1 (mInt.boxVecAdd u hu0 hu1 (singletonVecBox x)
        (boxVecSmulReal mInt u hu0 hu1 (RealInterval.singleton h) (singletonVecBox v))) := by
  rfl

/-- Order-2 Taylor-model evaluation of
`K = -r⁻¹ A · □F_{t+η}(X) + [I_n - A · □dF_{t+η}(X + r B)] · B`
constructed on `[0, h]` and evaluated on `[0, b]` in Algorithm 4
(`\label{algo:track:fast}`, `path-continuation.tex:1232-1238`). -/
def erratumOrder2KBox {n : ℕ} (F : ArithCircuit (n + 1) n) {S : Set ℝ}
    (mInt : AdaptiveIntervalModel S) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (t : ℝ) (x v : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ℝ) (hh : 0 ≤ h) (b : ℝ) (hb : 0 ≤ b) : Fin n → ComplexRectInterval :=
  let I : RealInterval := ⟨0, h, hh⟩
  let J : RealInterval := ⟨0, b, hb⟩
  let invR := mInt.boxInvPos u hu0 hu1 r
  let tTM := tmAffine (ComplexRectInterval.singleton (t : ℂ)) (ComplexRectInterval.singleton 1)
  let xTM : Fin n → Fin 4 → ComplexRectInterval :=
    fun i ↦ tmAffine (ComplexRectInterval.singleton (x i)) (ComplexRectInterval.singleton (v i))
  let xbBox := centeredUnitVecBox mInt u hu0 hu1 x r
  let xbTM : Fin n → Fin 4 → ComplexRectInterval :=
    fun i ↦ tmAffine (xbBox i) (ComplexRectInterval.singleton (v i))
  let valF := erratumEvalCircuitTM F mInt u hu0 hu1 I (Fin.cons tTM xTM)
  let jacF : Matrix (Fin n) (Fin n) (Fin 4 → ComplexRectInterval) := fun i j ↦
    erratumEvalJacTMNodeAux mInt u hu0 hu1 I (Fin.succ j) (Fin.cons tTM xbTM)
      F.nodes (F.outputs i).1 (F.outputs i).2
  let aVal : Fin n → Fin 4 → ComplexRectInterval := fun i ↦
    tmSum mInt u hu0 hu1 n (fun j ↦
      tmMul mInt u hu0 hu1 I (tmConst (ComplexRectInterval.singleton (A i j))) (valF j))
  let term1 : Fin n → Fin 4 → ComplexRectInterval :=
    fun i ↦ tmNeg (tmSmulReal mInt u hu0 hu1 invR (aVal i))
  let idSubAJac : Matrix (Fin n) (Fin n) (Fin 4 → ComplexRectInterval) := fun i j ↦
    tmSub mInt u hu0 hu1 (tmConst (idMatBox n i j))
      (tmSum mInt u hu0 hu1 n (fun k ↦
        tmMul mInt u hu0 hu1 I (tmConst (ComplexRectInterval.singleton (A i k))) (jacF k j)))
  let term2 : Fin n → Fin 4 → ComplexRectInterval := fun i ↦
    tmSum mInt u hu0 hu1 n (fun j ↦
      tmMul mInt u hu0 hu1 I (idSubAJac i j) (tmConst unitComplexBox))
  fun i ↦ tmEval mInt u hu0 hu1 J (tmAdd mInt u hu0 hu1 (term1 i) (term2 i))

/-- Definitional expansion of `erratumOrder2KBox`. -/
theorem erratumOrder2KBox_def {n : ℕ} (F : ArithCircuit (n + 1) n) {S : Set ℝ}
    (mInt : AdaptiveIntervalModel S) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (t : ℝ) (x v : Fin n → ℂ) (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ℝ) (hh : 0 ≤ h) (b : ℝ) (hb : 0 ≤ b) :
    erratumOrder2KBox F mInt u hu0 hu1 t x v r A h hh b hb =
      let I : RealInterval := ⟨0, h, hh⟩
      let J : RealInterval := ⟨0, b, hb⟩
      let invR := mInt.boxInvPos u hu0 hu1 r
      let tTM := tmAffine (ComplexRectInterval.singleton (t : ℂ))
        (ComplexRectInterval.singleton 1)
      let xTM : Fin n → Fin 4 → ComplexRectInterval := fun i ↦
        tmAffine (ComplexRectInterval.singleton (x i)) (ComplexRectInterval.singleton (v i))
      let xbBox := centeredUnitVecBox mInt u hu0 hu1 x r
      let xbTM : Fin n → Fin 4 → ComplexRectInterval := fun i ↦
        tmAffine (xbBox i) (ComplexRectInterval.singleton (v i))
      let valF := erratumEvalCircuitTM F mInt u hu0 hu1 I (Fin.cons tTM xTM)
      let jacF : Matrix (Fin n) (Fin n) (Fin 4 → ComplexRectInterval) := fun i j ↦
        erratumEvalJacTMNodeAux mInt u hu0 hu1 I (Fin.succ j) (Fin.cons tTM xbTM)
          F.nodes (F.outputs i).1 (F.outputs i).2
      let aVal : Fin n → Fin 4 → ComplexRectInterval := fun i ↦
        tmSum mInt u hu0 hu1 n (fun j ↦
          tmMul mInt u hu0 hu1 I (tmConst (ComplexRectInterval.singleton (A i j))) (valF j))
      let term1 : Fin n → Fin 4 → ComplexRectInterval := fun i ↦
        tmNeg (tmSmulReal mInt u hu0 hu1 invR (aVal i))
      let idSubAJac : Matrix (Fin n) (Fin n) (Fin 4 → ComplexRectInterval) := fun i j ↦
        tmSub mInt u hu0 hu1 (tmConst (idMatBox n i j))
          (tmSum mInt u hu0 hu1 n (fun k ↦
            tmMul mInt u hu0 hu1 I (tmConst (ComplexRectInterval.singleton (A i k))) (jacF k j)))
      let term2 : Fin n → Fin 4 → ComplexRectInterval := fun i ↦
        tmSum mInt u hu0 hu1 n (fun j ↦
          tmMul mInt u hu0 hu1 I (idSubAJac i j) (tmConst unitComplexBox))
      fun i ↦ tmEval mInt u hu0 hu1 J (tmAdd mInt u hu0 hu1 (term1 i) (term2 i)) := by rfl

/-- In `rationalExactModel`, multiplying `tmConst c` on the left by `tmAffine a₀ a₁`. -/
theorem rat_tmMul_const_left {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (c a₀ a₁ : ComplexRectInterval) :
    tmMul rationalExactModel u hu0 hu1 I (tmConst c) (tmAffine a₀ a₁) =
      tmAffine (c.mul a₀) (c.mul a₁) := by
  funext k
  fin_cases k <;> simp [tmMul, tmConst, tmAffine, rat_boxCMul hu0 hu1, rat_boxCAdd hu0 hu1,
    rat_boxSmulRealInterval hu0 hu1, singleton_zero_mul, mul_singleton_zero,
    smulReal_singleton_zero, add_singleton_zero]

/-- In `rationalExactModel`, multiplying `tmAffine a₀ a₁` on the right by `tmConst c`. -/
theorem rat_tmMul_const_right {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (a₀ a₁ c : ComplexRectInterval) :
    tmMul rationalExactModel u hu0 hu1 I (tmAffine a₀ a₁) (tmConst c) =
      tmAffine (a₀.mul c) (a₁.mul c) := by
  funext k
  fin_cases k <;> simp [tmMul, tmConst, tmAffine, rat_boxCMul hu0 hu1, rat_boxCAdd hu0 hu1,
    rat_boxSmulRealInterval hu0 hu1, singleton_zero_mul, mul_singleton_zero,
    smulReal_singleton_zero, singleton_zero_add, add_singleton_zero]

/-- In `rationalExactModel`, right multiplication by `tmConst (singleton 0)` is `tmConst 0`. -/
theorem rat_tmMul_zero_right {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    (P : Fin 4 → ComplexRectInterval) :
    tmMul rationalExactModel u hu0 hu1 I P (tmConst (ComplexRectInterval.singleton 0)) =
      tmConst (ComplexRectInterval.singleton 0) := by
  funext k
  fin_cases k <;> simp [tmMul, tmConst, rat_boxCMul hu0 hu1, rat_boxCAdd hu0 hu1,
    rat_boxSmulRealInterval hu0 hu1, mul_singleton_zero, smulReal_singleton_zero,
    add_singleton_zero]

/-- In `rationalExactModel`, addition of two affine order-2 Taylor models is affine. -/
theorem rat_tmAdd_affine {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (a₀ a₁ b₀ b₁ : ComplexRectInterval) :
    tmAdd rationalExactModel u hu0 hu1 (tmAffine a₀ a₁) (tmAffine b₀ b₁) =
      tmAffine (a₀.add b₀) (a₁.add b₁) := by
  funext k
  fin_cases k <;> simp [tmAdd, tmAffine, rat_boxCAdd hu0 hu1, singleton_add_singleton]

/-- In `rationalExactModel`, subtraction of two affine order-2 Taylor models is affine. -/
theorem rat_tmSub_affine {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (a₀ a₁ b₀ b₁ : ComplexRectInterval) :
    tmSub rationalExactModel u hu0 hu1 (tmAffine a₀ a₁) (tmAffine b₀ b₁) =
      tmAffine (a₀.sub b₀) (a₁.sub b₁) := by
  funext k
  fin_cases k <;> simp [tmSub, tmAffine, rat_boxCSub hu0 hu1, singleton_sub_singleton]

/-- Negation of an affine order-2 Taylor model is affine. -/
theorem tmNeg_affine (a₀ a₁ : ComplexRectInterval) :
    tmNeg (tmAffine a₀ a₁) = tmAffine a₀.neg a₁.neg := by
  funext k
  fin_cases k <;> simp [tmNeg, tmAffine, cbox_neg_singleton]

/-- In `rationalExactModel`, real-interval scalar multiplication of an affine model is affine. -/
theorem rat_tmSmulReal_affine {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) (a₀ a₁ : ComplexRectInterval) :
    tmSmulReal rationalExactModel u hu0 hu1 I (tmAffine a₀ a₁) =
      tmAffine (ComplexRectInterval.smulReal I a₀) (ComplexRectInterval.smulReal I a₁) := by
  funext k
  fin_cases k <;> simp [tmSmulReal, tmAffine, rat_boxSmulRealInterval hu0 hu1,
    smulReal_singleton_zero]

/-- In `rationalExactModel`, `tmSum` over `Fin 1` evaluates to `f 0`. -/
theorem rat_tmSum_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (f : Fin 1 → Fin 4 → ComplexRectInterval) :
    tmSum rationalExactModel u hu0 hu1 1 f = f 0 := by
  funext k
  change (Fin.foldl 1 (fun acc j ↦ tmAdd rationalExactModel u hu0 hu1 acc (f j))
    (tmConst (ComplexRectInterval.singleton 0))) k = f 0 k
  rw [Fin.foldl_succ_last, Fin.foldl_zero, show Fin.last 0 = (0 : Fin 1) from rfl]
  fin_cases k <;> simp [tmAdd, tmConst, rat_boxCAdd hu0 hu1, singleton_zero_add]

/-- In `rationalExactModel`, `tmEval` on an affine Taylor model equals `a₀.add (smulReal J a₁)`. -/
theorem rat_tmEval_affine {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (J : RealInterval)
    (a₀ a₁ : ComplexRectInterval) :
    tmEval rationalExactModel u hu0 hu1 J (tmAffine a₀ a₁) =
      a₀.add (ComplexRectInterval.smulReal J a₁) := by
  simp [tmEval, tmAffine, rat_boxCAdd hu0 hu1, rat_boxSmulRealInterval hu0 hu1,
    smulReal_singleton_zero, add_singleton_zero]

/-- A constant order-2 Taylor model equals an affine one with zero linear coefficient. -/
theorem tmConst_eq_tmAffine (c : ComplexRectInterval) :
    tmConst c = tmAffine c (ComplexRectInterval.singleton 0) := by
  funext k; fin_cases k <;> rfl

end Order2TaylorModelHelpers

end

end Papers.arxiv_2401_17973
