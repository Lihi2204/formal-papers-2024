module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinmi Hwang, Sejong Kim, "Near-order
   relation of power means", arXiv:2407.07438, https://arxiv.org/abs/2407.07438. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07438.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef

/-!
# Arithmetic and Metric Geometric Two-Variable Means and Erratum 1

Definitions and core properties of the two-variable weighted arithmetic mean `arithMean₂`
(`\nabla_t`) and metric geometric mean `metricGeomMean` (`\#_t`, `\eqref{E:metric-geomean}`),
including Thompson metric contraction/continuity (`continuous_metricGeomMean_Icc`), the two
repaired `\eqref{E:continuity}` bounds, and **Erratum 1** (`not_literal_eq_continuity`
disproving the literal inequality `\eqref{E:continuity}` in `main.tex:167`).

## Main declarations

* Commutation & ring-inverse helpers: `commute_cfc_of_commute`, `commute_ringInverse`,
  `ringInverse_eq_of_mul_eq_one`.
* Two-variable weighted arithmetic mean: `arithMean₂`, `arithMean₂_def`, `arithMean₂_apply`,
  `arithMean₂_zero`, `arithMean₂_one`, `arithMean₂_self`, `arithMean₂_one_sub`,
  `isStrictlyPositive_arithMean₂`, `arithMean₂_isSelfAdjoint`, `commute_arithMean₂_one_left`,
  `arithMean₂_mono`, `arithMean₂_conj`.
* Weighted metric geometric mean & continuity: `metricGeomMean`, `metricGeomMean_def`,
  `metricGeomMean_apply`, `metricGeomMean_half`, `metricGeomMean_isStrictlyPositive`,
  `metricGeomMean_zero`, `metricGeomMean_one`, `metricGeomMean_self`, `metricGeomMean_one_left`,
  `metricGeomMean_one_right`, `metricGeomMean_one_sub`, `metricGeomMean_conj`,
  `metricGeomMean_ringInverse`, `metricGeomMean_smul`, `metricGeomMean_mono_right`,
  `metricGeomMean_mono_left`, `metricGeomMean_mono`, `thompsonDist_metricGeomMean_fixed_t`,
  `thompsonDist_metricGeomMean_param`, `thompsonDist_metricGeomMean_le_right`,
  `thompsonDist_metricGeomMean_le_left`, `continuous_metricGeomMean_Icc`,
  `not_literal_eq_continuity`.
-/

public section

namespace Papers.arxiv_2407_07438

open Filter Matrix Ring Set Topology
open scoped CStarAlgebra Matrix.Norms.L2Operator MatrixOrder

section Helpers

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Commuting self-adjoint elements commute after applying continuous functional calculus. -/
theorem commute_cfc_of_commute {u v : A} (hu : IsSelfAdjoint u) (hv : IsSelfAdjoint v)
    (huv : Commute u v) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (spectrum ℝ u) := by cfc_cont_tac)
    (hg : ContinuousOn g (spectrum ℝ v) := by cfc_cont_tac) :
    Commute (cfc f u) (cfc g v) := by
  have h1 : cfc f u * v = v * cfc f u :=
    cfc_mul_eq_mul_cfc_of_intertwine hu hu huv f hf hf
  exact (cfc_mul_eq_mul_cfc_of_intertwine hv hv h1.symm g hg hg).symm

omit [PartialOrder A] [StarOrderedRing A] in
/-- Inversion preserves commutation for units. -/
theorem commute_ringInverse {u v : A} (hu : IsUnit u) (huv : Commute u v) :
    Commute u⁻¹ʳ v := by
  change u⁻¹ʳ * v = v * u⁻¹ʳ
  calc u⁻¹ʳ * v = u⁻¹ʳ * v * (u * u⁻¹ʳ) := by rw [Ring.mul_inverse_cancel u hu, mul_one]
    _ = u⁻¹ʳ * (v * u) * u⁻¹ʳ := by simp only [mul_assoc]
    _ = (u⁻¹ʳ * u) * v * u⁻¹ʳ := by rw [← huv.eq]; simp only [mul_assoc]
    _ = v * u⁻¹ʳ := by rw [Ring.inverse_mul_cancel u hu, one_mul]

omit [PartialOrder A] [StarOrderedRing A] in
/-- If `u` is a unit and `u * v = 1`, then `u⁻¹ʳ = v`. -/
theorem ringInverse_eq_of_mul_eq_one {u v : A} (hu : IsUnit u) (huv : u * v = 1) :
    u⁻¹ʳ = v :=
  calc u⁻¹ʳ = u⁻¹ʳ * (u * v) := by rw [huv, mul_one]
    _ = (u⁻¹ʳ * u) * v := by simp only [mul_assoc]
    _ = v := by rw [Ring.inverse_mul_cancel u hu, one_mul]

end Helpers

section ArithmeticAndMetricMeans

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-! ### Weighted Arithmetic Mean `\nabla_t` -/

/-- Weighted two-variable arithmetic mean $A \nabla_t B = (1 - t) A + t B$. -/
@[expose] noncomputable def arithMean₂ (t : ℝ) (a b : A) : A :=
  (1 - t) • a + t • b

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `arithMean₂`. -/
theorem arithMean₂_def (t : ℝ) (a b : A) :
    arithMean₂ t a b = (1 - t) • a + t • b := rfl

omit [PartialOrder A] [StarOrderedRing A] in
@[grind =]
lemma arithMean₂_apply (t : ℝ) (a b : A) :
    arithMean₂ t a b = (1 - t) • a + t • b := rfl

omit [PartialOrder A] [StarOrderedRing A] in
@[simp, grind =]
theorem arithMean₂_zero (a b : A) : arithMean₂ 0 a b = a := by
  simp [arithMean₂_def]

omit [PartialOrder A] [StarOrderedRing A] in
@[simp, grind =]
theorem arithMean₂_one (a b : A) : arithMean₂ 1 a b = b := by
  simp [arithMean₂_def]

omit [PartialOrder A] [StarOrderedRing A] in
@[simp, grind =]
theorem arithMean₂_self (t : ℝ) (a : A) : arithMean₂ t a a = a := by
  rw [arithMean₂_def, ← add_smul, sub_add_cancel, one_smul]

omit [PartialOrder A] [StarOrderedRing A] in
theorem arithMean₂_one_sub (t : ℝ) (a b : A) :
    arithMean₂ t a b = arithMean₂ (1 - t) b a := by
  rw [arithMean₂_def, arithMean₂_def, sub_sub_cancel, add_comm]

theorem isStrictlyPositive_arithMean₂ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (arithMean₂ t a b) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using ha
  · rw [arithMean₂_def, add_comm]
    exact (hb.smul ht0).add_nonneg (smul_nonneg (sub_nonneg.mpr ht.2) ha.nonneg)

omit [PartialOrder A] [StarOrderedRing A] in
theorem arithMean₂_isSelfAdjoint (t : ℝ) {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (arithMean₂ t a b) := by
  simp only [arithMean₂_def, isSelfAdjoint_iff, star_add, star_smul, star_trivial,
    ha.star_eq, hb.star_eq]

omit [PartialOrder A] [StarOrderedRing A] in
theorem commute_arithMean₂_one_left (s t : ℝ) (c : A) :
    Commute (arithMean₂ s 1 c) (arithMean₂ t 1 c) := by
  have hmul (x y : ℝ) :
      arithMean₂ x 1 c * arithMean₂ y 1 c =
        ((1 - x) * (1 - y)) • (1 : A) + ((1 - x) * y + x * (1 - y)) • c +
          (x * y) • (c * c) := by
    rw [arithMean₂_def, arithMean₂_def, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
    rw [mul_comm (1 - y) (1 - x), mul_comm y (1 - x), mul_comm (1 - y) x, mul_comm y x,
      add_assoc (((1 - x) * (1 - y)) • (1 : A)),
      ← add_assoc (((1 - x) * y) • c), ← add_smul, ← add_assoc]
  change arithMean₂ s 1 c * arithMean₂ t 1 c = arithMean₂ t 1 c * arithMean₂ s 1 c
  rw [hmul s t, hmul t s, mul_comm (1 - s) (1 - t), mul_comm s t,
    show (1 - s) * t + s * (1 - t) = (1 - t) * s + t * (1 - s) by ring]

theorem arithMean₂_mono {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b c d : A}
    (hac : a ≤ c) (hbd : b ≤ d) :
    arithMean₂ t a b ≤ arithMean₂ t c d :=
  add_le_add (smul_le_smul_of_nonneg_left hac (sub_nonneg.mpr ht.2))
    (smul_le_smul_of_nonneg_left hbd ht.1)

omit [PartialOrder A] [StarOrderedRing A] in
theorem arithMean₂_conj (t : ℝ) (c a b : A) :
    c * arithMean₂ t a b * star c = arithMean₂ t (c * a * star c) (c * b * star c) := by
  simp only [arithMean₂_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]

/-! ### Metric Geometric Mean `\#_t` (`\eqref{E:metric-geomean}`) -/

/-- Weighted metric geometric mean $A \#_t B = A^{1/2}(A^{-1/2} B A^{-1/2})^t A^{1/2}$
(`\eqref{E:metric-geomean}`). -/
@[expose] noncomputable def metricGeomMean (t : ℝ) (a b : A) : A :=
  CFC.conjSqrt a ((CFC.conjSqrt a⁻¹ʳ b) ^ t)

/-- Definitional unfolding of `metricGeomMean`. -/
theorem metricGeomMean_def (t : ℝ) (a b : A) :
    metricGeomMean t a b = CFC.conjSqrt a ((CFC.conjSqrt a⁻¹ʳ b) ^ t) := rfl

@[grind =]
lemma metricGeomMean_apply (t : ℝ) (a b : A) :
    metricGeomMean t a b = CFC.conjSqrt a ((CFC.conjSqrt a⁻¹ʳ b) ^ t) := rfl

@[grind =]
theorem metricGeomMean_half (a b : A) :
    metricGeomMean (1 / 2 : ℝ) a b = CStarAlgebra.geomMean a b := by
  rw [metricGeomMean_def, CStarAlgebra.geomMean_def, CFC.sqrt_eq_rpow]

theorem metricGeomMean_isStrictlyPositive (t : ℝ) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    IsStrictlyPositive (metricGeomMean t a b) := by
  rw [metricGeomMean_def, CFC.isStrictlyPositive_conjSqrt_iff a _ ha]
  exact ((CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb).rpow _ t

@[simp, grind =]
theorem metricGeomMean_zero {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    metricGeomMean 0 a b = a := by
  have hmid := (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  rw [metricGeomMean_def, CFC.rpow_zero _ hmid.nonneg, CFC.conjSqrt_one a ha.nonneg]

@[simp, grind =]
theorem metricGeomMean_one {a b : A} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    metricGeomMean 1 a b = b := by
  have hmid := (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  rw [metricGeomMean_def, CFC.rpow_one _ hmid.nonneg, CFC.conjSqrt_conjSqrt_ringInverse a b ha]

@[simp, grind =]
theorem metricGeomMean_self (t : ℝ) {a : A} (ha : IsStrictlyPositive a) :
    metricGeomMean t a a = a := by
  rw [metricGeomMean_def, CFC.conjSqrt_ringInverse_self a ha, CFC.one_rpow,
    CFC.conjSqrt_one a ha.nonneg]

@[simp, grind =]
theorem metricGeomMean_one_left (t : ℝ) (b : A) :
    metricGeomMean t 1 b = b ^ t := by
  simp [metricGeomMean_def, CFC.conjSqrt_apply]

@[simp, grind =]
theorem metricGeomMean_one_right (t : ℝ) {a : A} (ha : IsStrictlyPositive a) :
    metricGeomMean t a 1 = a ^ (1 - t) := by
  have h1 : CFC.sqrt a = a ^ (1 / 2 : ℝ) := CFC.sqrt_eq_rpow
  have har : a⁻¹ʳ = a ^ (-1 : ℝ) := CFC.inverse_eq_rpow_neg_one ha
  rw [metricGeomMean_def, CFC.conjSqrt_one a⁻¹ʳ ha.ringInverse.nonneg, har,
    CFC.rpow_rpow a (-1) t ha, CFC.conjSqrt_apply, h1, ← CFC.rpow_add ha.isUnit,
    ← CFC.rpow_add ha.isUnit]
  congr 1
  ring

theorem metricGeomMean_one_sub (t : ℝ) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    metricGeomMean t a b = metricGeomMean (1 - t) b a := by
  let m : A := CFC.sqrt a⁻¹ʳ * CFC.sqrt b
  have hm : IsUnit m := ha.ringInverse.isUnit_cfcSqrt.mul hb.isUnit_cfcSqrt
  have hms : star m = CFC.sqrt b * CFC.sqrt a⁻¹ʳ := by
    rw [star_mul, (CFC.sqrt_nonneg (a := a⁻¹ʳ)).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg (a := b)).isSelfAdjoint.star_eq]
  have hmm : m * star m = CFC.conjSqrt a⁻¹ʳ b := by
    rw [CFC.conjSqrt_apply]
    dsimp only [m]
    rw [hms]
    calc CFC.sqrt a⁻¹ʳ * CFC.sqrt b * (CFC.sqrt b * CFC.sqrt a⁻¹ʳ)
        = CFC.sqrt a⁻¹ʳ * (CFC.sqrt b * CFC.sqrt b) * CFC.sqrt a⁻¹ʳ := by simp only [mul_assoc]
      _ = CFC.sqrt a⁻¹ʳ * b * CFC.sqrt a⁻¹ʳ := by rw [CFC.sqrt_mul_sqrt_self b hb.nonneg]
  have hsmm : star m * m = (CFC.conjSqrt b⁻¹ʳ a)⁻¹ʳ := by
    have hconj : CFC.conjSqrt b a⁻¹ʳ = (CFC.conjSqrt b⁻¹ʳ a)⁻¹ʳ := by
      have h := CFC.ringInverse_conjSqrt b⁻¹ʳ a
      simpa only [Ring.inverse_inverse hb.isUnit] using h.symm
    rw [← hconj, CFC.conjSqrt_apply]
    dsimp only [m]
    rw [hms]
    calc CFC.sqrt b * CFC.sqrt a⁻¹ʳ * (CFC.sqrt a⁻¹ʳ * CFC.sqrt b)
        = CFC.sqrt b * (CFC.sqrt a⁻¹ʳ * CFC.sqrt a⁻¹ʳ) * CFC.sqrt b := by simp only [mul_assoc]
      _ = CFC.sqrt b * a⁻¹ʳ * CFC.sqrt b := by
          rw [CFC.sqrt_mul_sqrt_self a⁻¹ʳ ha.ringInverse.nonneg]
  have hmid_b := (CFC.isStrictlyPositive_conjSqrt_iff b⁻¹ʳ a hb.ringInverse).mpr ha
  have hrpow : (CFC.conjSqrt a⁻¹ʳ b) ^ t = m * ((CFC.conjSqrt b⁻¹ʳ a) ^ (1 - t)) * star m := by
    rw [← hmm, rpow_mul_star_self_eq hm t, hsmm]
    have hinv_rpow : ((CFC.conjSqrt b⁻¹ʳ a)⁻¹ʳ) ^ (t - 1) = (CFC.conjSqrt b⁻¹ʳ a) ^ (1 - t) := by
      calc ((CFC.conjSqrt b⁻¹ʳ a)⁻¹ʳ) ^ (t - 1)
          = ((hmid_b.isUnit.unit⁻¹ : Aˣ) : A) ^ (t - 1) := by
              rw [← Ring.inverse_unit, IsUnit.unit_spec]
        _ = (hmid_b.isUnit.unit : A) ^ (-(t - 1)) :=
            (CFC.rpow_neg hmid_b.isUnit.unit (t - 1)
              (by simpa [IsUnit.unit_spec] using hmid_b.nonneg)).symm
        _ = (CFC.conjSqrt b⁻¹ʳ a) ^ (1 - t) := by rw [neg_sub, IsUnit.unit_spec]
    rw [hinv_rpow]
  have hL : CFC.sqrt a * m = CFC.sqrt b := by
    dsimp only [m]
    rw [← mul_assoc, sqrt_mul_sqrt_ringInverse ha, one_mul]
  have hR : star m * CFC.sqrt a = CFC.sqrt b := by
    rw [hms, mul_assoc, sqrt_ringInverse_mul_sqrt ha, mul_one]
  calc metricGeomMean t a b
      = CFC.sqrt a * (m * ((CFC.conjSqrt b⁻¹ʳ a) ^ (1 - t)) * star m) * CFC.sqrt a := by
          rw [metricGeomMean_def, CFC.conjSqrt_apply (c := a), hrpow]
    _ = (CFC.sqrt a * m) * ((CFC.conjSqrt b⁻¹ʳ a) ^ (1 - t)) * (star m * CFC.sqrt a) := by
          simp only [mul_assoc]
    _ = metricGeomMean (1 - t) b a := by
          rw [hL, hR, metricGeomMean_def, CFC.conjSqrt_apply (c := b)]

theorem metricGeomMean_conj (t : ℝ) {c a b : A} (hc : IsUnit c)
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    c * metricGeomMean t a b * star c = metricGeomMean t (c * a * star c) (c * b * star c) := by
  let a' : A := c * a * star c
  let b' : A := c * b * star c
  have ha' : IsStrictlyPositive a' := isStrictlyPositive_conj_of_isUnit hc ha
  let v : A := CFC.sqrt a'⁻¹ʳ * c * CFC.sqrt a
  have hvs : star v = CFC.sqrt a * star c * CFC.sqrt a'⁻¹ʳ := by
    simp only [v, star_mul, (CFC.sqrt_nonneg (a := a'⁻¹ʳ)).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg (a := a)).isSelfAdjoint.star_eq, mul_assoc]
  have hv1 : v * star v = 1 := by
    rw [← CFC.conjSqrt_ringInverse_self a' ha', CFC.conjSqrt_apply]
    dsimp only [v]
    rw [hvs]
    calc CFC.sqrt a'⁻¹ʳ * c * CFC.sqrt a * (CFC.sqrt a * star c * CFC.sqrt a'⁻¹ʳ)
        = CFC.sqrt a'⁻¹ʳ * (c * (CFC.sqrt a * CFC.sqrt a) * star c) * CFC.sqrt a'⁻¹ʳ := by
            simp only [mul_assoc]
      _ = CFC.sqrt a'⁻¹ʳ * a' * CFC.sqrt a'⁻¹ʳ := by rw [CFC.sqrt_mul_sqrt_self a ha.nonneg]
  have hv2 : star v * v = 1 := by
    have ha'_inv := ringInverse_conj_of_isUnit hc ha.isUnit
    let ci : A := ↑hc.unit⁻¹
    have hci : ci * c = 1 := hc.val_inv_mul
    have hsci : star c * star ci = 1 := by
      simpa only [star_mul, star_one] using congrArg star hci
    have hconj1 : CFC.conjSqrt a a⁻¹ʳ = 1 := by
      simpa only [Ring.inverse_inverse ha.isUnit] using
        CFC.conjSqrt_ringInverse_self a⁻¹ʳ ha.ringInverse
    rw [← hconj1, CFC.conjSqrt_apply]
    dsimp only [v]
    rw [hvs]
    calc CFC.sqrt a * star c * CFC.sqrt a'⁻¹ʳ * (CFC.sqrt a'⁻¹ʳ * c * CFC.sqrt a)
        = CFC.sqrt a * (star c * (CFC.sqrt a'⁻¹ʳ * CFC.sqrt a'⁻¹ʳ) * c) * CFC.sqrt a := by
            simp only [mul_assoc]
      _ = CFC.sqrt a * (star c * a'⁻¹ʳ * c) * CFC.sqrt a := by
            rw [CFC.sqrt_mul_sqrt_self a'⁻¹ʳ ha'.ringInverse.nonneg]
      _ = CFC.sqrt a * ((star c * star ci) * a⁻¹ʳ * (ci * c)) * CFC.sqrt a := by
            change CFC.sqrt a * (star c * (c * a * star c)⁻¹ʳ * c) * CFC.sqrt a = _
            rw [ha'_inv]; simp only [ci, mul_assoc]
      _ = CFC.sqrt a * a⁻¹ʳ * CFC.sqrt a := by rw [hci, hsci, one_mul, mul_one]
  have hv_unit : v ∈ unitary A := ⟨hv2, hv1⟩
  have hconj : CFC.conjSqrt a'⁻¹ʳ b' = v * CFC.conjSqrt a⁻¹ʳ b * star v := by
    rw [CFC.conjSqrt_apply, CFC.conjSqrt_apply]
    dsimp only [v, b']
    rw [hvs]
    calc CFC.sqrt a'⁻¹ʳ * (c * b * star c) * CFC.sqrt a'⁻¹ʳ
        = CFC.sqrt a'⁻¹ʳ * (c * ((CFC.sqrt a * CFC.sqrt a⁻¹ʳ) * b *
            (CFC.sqrt a⁻¹ʳ * CFC.sqrt a)) * star c) * CFC.sqrt a'⁻¹ʳ := by
            rw [sqrt_mul_sqrt_ringInverse ha, sqrt_ringInverse_mul_sqrt ha, one_mul, mul_one]
      _ = CFC.sqrt a'⁻¹ʳ * c * CFC.sqrt a * (CFC.sqrt a⁻¹ʳ * b * CFC.sqrt a⁻¹ʳ) *
            (CFC.sqrt a * star c * CFC.sqrt a'⁻¹ʳ) := by simp only [mul_assoc]
  have hmid := (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  have hL : CFC.sqrt a' * v = c * CFC.sqrt a := by
    dsimp only [v]
    rw [← mul_assoc, ← mul_assoc, sqrt_mul_sqrt_ringInverse ha', one_mul]
  have hR : star v * CFC.sqrt a' = CFC.sqrt a * star c := by
    rw [hvs, mul_assoc, mul_assoc, sqrt_ringInverse_mul_sqrt ha', mul_one]
  symm
  calc metricGeomMean t a' b'
      = CFC.sqrt a' * (v * ((CFC.conjSqrt a⁻¹ʳ b) ^ t) * star v) * CFC.sqrt a' := by
          rw [metricGeomMean_def, CFC.conjSqrt_apply (c := a'), hconj,
            rpow_unitary_conj hv_unit hmid t]
    _ = (CFC.sqrt a' * v) * ((CFC.conjSqrt a⁻¹ʳ b) ^ t) * (star v * CFC.sqrt a') := by
          simp only [mul_assoc]
    _ = c * metricGeomMean t a b * star c := by
          rw [hL, hR, metricGeomMean_def, CFC.conjSqrt_apply (c := a)]; simp only [mul_assoc]

theorem metricGeomMean_ringInverse (t : ℝ) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    (metricGeomMean t a b)⁻¹ʳ = metricGeomMean t a⁻¹ʳ b⁻¹ʳ := by
  let x : A := CFC.conjSqrt a⁻¹ʳ b
  have hx : IsStrictlyPositive x :=
    (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  have hy_eq : x⁻¹ʳ = CFC.conjSqrt a b⁻¹ʳ := by
    have h := CFC.ringInverse_conjSqrt a⁻¹ʳ b
    simpa only [x, Ring.inverse_inverse ha.isUnit] using h
  have hrpow_inv : (x⁻¹ʳ) ^ t = x ^ (-t) := by
    calc (x⁻¹ʳ) ^ t = ((hx.isUnit.unit⁻¹ : Aˣ) : A) ^ t := by
          rw [← Ring.inverse_unit, IsUnit.unit_spec]
      _ = (hx.isUnit.unit : A) ^ (-t) :=
          (CFC.rpow_neg hx.isUnit.unit t (by simpa [IsUnit.unit_spec] using hx.nonneg)).symm
      _ = x ^ (-t) := by rw [IsUnit.unit_spec]
  have hprod_mid : x ^ t * (CFC.conjSqrt a b⁻¹ʳ) ^ t = 1 := by
    rw [← hy_eq, hrpow_inv, ← CFC.rpow_add hx.isUnit, add_neg_cancel, CFC.rpow_zero _ hx.nonneg]
  have hprod : metricGeomMean t a b * metricGeomMean t a⁻¹ʳ b⁻¹ʳ = 1 := by
    rw [metricGeomMean_def, metricGeomMean_def, Ring.inverse_inverse ha.isUnit,
      CFC.conjSqrt_apply (c := a), CFC.conjSqrt_apply (c := a⁻¹ʳ)]
    change CFC.sqrt a * (x ^ t) * CFC.sqrt a *
        (CFC.sqrt a⁻¹ʳ * (CFC.conjSqrt a b⁻¹ʳ) ^ t * CFC.sqrt a⁻¹ʳ) = 1
    calc CFC.sqrt a * (x ^ t) * CFC.sqrt a *
          (CFC.sqrt a⁻¹ʳ * (CFC.conjSqrt a b⁻¹ʳ) ^ t * CFC.sqrt a⁻¹ʳ)
        = CFC.sqrt a * (x ^ t * ((CFC.sqrt a * CFC.sqrt a⁻¹ʳ) *
            (CFC.conjSqrt a b⁻¹ʳ) ^ t)) * CFC.sqrt a⁻¹ʳ := by simp only [mul_assoc]
      _ = CFC.sqrt a * (x ^ t * (CFC.conjSqrt a b⁻¹ʳ) ^ t) * CFC.sqrt a⁻¹ʳ := by
          rw [sqrt_mul_sqrt_ringInverse ha, one_mul]
      _ = 1 := by rw [hprod_mid, mul_one, sqrt_mul_sqrt_ringInverse ha]
  exact ringInverse_eq_of_mul_eq_one (metricGeomMean_isStrictlyPositive t ha hb).isUnit hprod

theorem metricGeomMean_smul (t : ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    metricGeomMean t (α • a) (β • b) = (α ^ (1 - t) * β ^ t) • metricGeomMean t a b := by
  rw [metricGeomMean_def, CFC.conjSqrt_apply (c := α • a), ringInverse_pos_smul hα ha.isUnit,
    sqrt_smul_of_isStrictlyPositive hα ha]
  have hmid_smul :
      CFC.conjSqrt (α⁻¹ • a⁻¹ʳ) (β • b) = (α⁻¹ * β) • CFC.conjSqrt a⁻¹ʳ b := by
    rw [CFC.conjSqrt_apply, CFC.conjSqrt_apply,
      sqrt_smul_of_isStrictlyPositive (inv_pos.mpr hα) ha.ringInverse]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    calc Real.sqrt α⁻¹ * (β * Real.sqrt α⁻¹)
        = (Real.sqrt α⁻¹ * Real.sqrt α⁻¹) * β := by ring
      _ = α⁻¹ * β := by rw [Real.mul_self_sqrt (inv_pos.mpr hα).le]
  have hmid := (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  rw [hmid_smul,
    CStarAlgebra.smul_rpow_of_isStrictlyPositive (mul_pos (inv_pos.mpr hα) hβ) hmid t]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← CFC.conjSqrt_apply (c := a) (a := (CFC.conjSqrt a⁻¹ʳ b) ^ t), ← metricGeomMean_def]
  congr 1
  rw [Real.mul_rpow (inv_pos.mpr hα).le hβ.le, Real.inv_rpow hα.le]
  calc Real.sqrt α * ((α ^ t)⁻¹ * β ^ t * Real.sqrt α)
      = (Real.sqrt α * Real.sqrt α) * (α ^ t)⁻¹ * β ^ t := by ring
    _ = α * (α ^ t)⁻¹ * β ^ t := by rw [Real.mul_self_sqrt hα.le]
    _ = α ^ (1 - t) * β ^ t := by rw [Real.rpow_sub hα, Real.rpow_one]; ring

theorem metricGeomMean_mono_right {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b d : A}
    (hbd : b ≤ d) :
    metricGeomMean t a b ≤ metricGeomMean t a d := by
  rw [metricGeomMean_def, metricGeomMean_def]
  exact CFC.conjSqrt_le_conjSqrt (CFC.rpow_le_rpow ht (CFC.conjSqrt_le_conjSqrt hbd))

theorem metricGeomMean_mono_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b c : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) (hc : IsStrictlyPositive c)
    (hac : a ≤ c) :
    metricGeomMean t a b ≤ metricGeomMean t c b := by
  rw [metricGeomMean_one_sub t ha hb, metricGeomMean_one_sub t hc hb]
  exact metricGeomMean_mono_right ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ hac

theorem metricGeomMean_mono {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b c d : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hc : IsStrictlyPositive c) (hac : a ≤ c) (hbd : b ≤ d) :
    metricGeomMean t a b ≤ metricGeomMean t c d :=
  (metricGeomMean_mono_left ht ha hb hc hac).trans (metricGeomMean_mono_right ht hbd)

/-! ### Thompson Bounds and Continuity for `metricGeomMean` (with Erratum 1) -/

theorem thompsonDist_metricGeomMean_fixed_t {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b c d : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hc : IsStrictlyPositive c) (hd : IsStrictlyPositive d) :
    CStarAlgebra.thompsonDist (metricGeomMean t a b) (metricGeomMean t c d) ≤
      (1 - t) * CStarAlgebra.thompsonDist a c + t * CStarAlgebra.thompsonDist b d := by
  let r₁ := CStarAlgebra.thompsonDist a c
  let r₂ := CStarAlgebra.thompsonDist b d
  let r := (1 - t) * r₁ + t * r₂
  have hr₁ : 0 ≤ r₁ := CStarAlgebra.thompsonDist_nonneg a c
  have hr₂ : 0 ≤ r₂ := CStarAlgebra.thompsonDist_nonneg b d
  have hr : 0 ≤ r := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hr₁) (mul_nonneg ht.1 hr₂)
  obtain ⟨hlow₁, hhigh₁⟩ := CStarAlgebra.thompsonDist_bounds ha hc
  obtain ⟨hlow₂, hhigh₂⟩ := CStarAlgebra.thompsonDist_bounds hb hd
  refine (CStarAlgebra.thompsonDist_le_iff (metricGeomMean_isStrictlyPositive t ha hb)
    (metricGeomMean_isStrictlyPositive t hc hd) hr).mpr ⟨?_, ?_⟩
  · have hm := metricGeomMean_mono ht (ha.smul (Real.exp_pos (-r₁)))
      (hb.smul (Real.exp_pos (-r₂))) hc hlow₁ hlow₂
    rw [metricGeomMean_smul t (Real.exp_pos (-r₁)) (Real.exp_pos (-r₂)) ha hb,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hm
    have hexp : (-r₁) * (1 - t) + (-r₂) * t = -r := by dsimp only [r]; ring
    rwa [hexp] at hm
  · have hm := metricGeomMean_mono ht hc hd (ha.smul (Real.exp_pos r₁)) hhigh₁ hhigh₂
    rw [metricGeomMean_smul t (Real.exp_pos r₁) (Real.exp_pos r₂) ha hb,
      ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hm
    have hexp : r₁ * (1 - t) + r₂ * t = r := by dsimp only [r]; ring
    rwa [hexp] at hm

theorem thompsonDist_metricGeomMean_param (s t : ℝ) {a b : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b) :
    CStarAlgebra.thompsonDist (metricGeomMean s a b) (metricGeomMean t a b) =
      |s - t| * CStarAlgebra.thompsonDist a b := by
  let x : A := CFC.conjSqrt a⁻¹ʳ b
  have hx : IsStrictlyPositive x :=
    (CFC.isStrictlyPositive_conjSqrt_iff a⁻¹ʳ b ha.ringInverse).mpr hb
  have hs_sp : IsStrictlyPositive (x ^ s) := hx.rpow x s
  have ht_sp : IsStrictlyPositive (x ^ t) := hx.rpow x t
  have hsa_sqrt : star (CFC.sqrt a) = CFC.sqrt a := (CFC.sqrt_nonneg (a := a)).isSelfAdjoint.star_eq
  have h1 : CStarAlgebra.thompsonDist (metricGeomMean s a b) (metricGeomMean t a b) =
      CStarAlgebra.thompsonDist (x ^ s) (x ^ t) := by
    rw [metricGeomMean_def, metricGeomMean_def]
    change CStarAlgebra.thompsonDist (CFC.conjSqrt a (x ^ s)) (CFC.conjSqrt a (x ^ t)) = _
    rw [CFC.conjSqrt_apply (c := a) (a := x ^ s), CFC.conjSqrt_apply (c := a) (a := x ^ t),
      show CFC.sqrt a * x ^ s * CFC.sqrt a = CFC.sqrt a * x ^ s * star (CFC.sqrt a) by
        rw [hsa_sqrt],
      show CFC.sqrt a * x ^ t * CFC.sqrt a = CFC.sqrt a * x ^ t * star (CFC.sqrt a) by
        rw [hsa_sqrt]]
    exact CStarAlgebra.thompsonDist_conj ha.isUnit_cfcSqrt hs_sp ht_sp
  have hsqrt_xs_inv : CFC.sqrt (x ^ s)⁻¹ʳ = x ^ (-s / 2) := by
    rw [CFC.sqrt_eq_rpow, CFC.inverse_eq_rpow_neg_one hs_sp, CFC.rpow_rpow x s (-1) hx,
      CFC.rpow_rpow x (s * -1) (1 / 2) hx]
    congr 1; ring
  have hconj_xs_xt : CFC.conjSqrt (x ^ s)⁻¹ʳ (x ^ t) = x ^ (t - s) := by
    rw [CFC.conjSqrt_apply, hsqrt_xs_inv, ← CFC.rpow_add hx.isUnit, ← CFC.rpow_add hx.isUnit]
    congr 1; ring
  rw [h1, CStarAlgebra.thompsonDist_def, hconj_xs_xt, log_rpow hx (t - s), norm_smul,
    Real.norm_eq_abs, abs_sub_comm, CStarAlgebra.thompsonDist_def]

/-- Repaired `\eqref{E:continuity}` bound 1 (with `d_T(A, B)` on `|s - t|`). -/
theorem thompsonDist_metricGeomMean_le_right {s t : ℝ} (_hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {a b c d : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hc : IsStrictlyPositive c) (hd : IsStrictlyPositive d) :
    CStarAlgebra.thompsonDist (metricGeomMean s a b) (metricGeomMean t c d) ≤
      (1 - t) * CStarAlgebra.thompsonDist a c + t * CStarAlgebra.thompsonDist b d +
        |s - t| * CStarAlgebra.thompsonDist a b := by
  have h1 := thompsonDist_metricGeomMean_param s t ha hb
  have h2 := thompsonDist_metricGeomMean_fixed_t ht ha hb hc hd
  have htri := CStarAlgebra.thompsonDist_triangle (metricGeomMean_isStrictlyPositive s ha hb)
    (metricGeomMean_isStrictlyPositive t ha hb) (metricGeomMean_isStrictlyPositive t hc hd)
  linarith

/-- Repaired `\eqref{E:continuity}` bound 2 (with `s` on `d_T(A, C)` and `d_T(B, D)`). -/
theorem thompsonDist_metricGeomMean_le_left {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (_ht : t ∈ Icc (0 : ℝ) 1) {a b c d : A}
    (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (hc : IsStrictlyPositive c) (hd : IsStrictlyPositive d) :
    CStarAlgebra.thompsonDist (metricGeomMean s a b) (metricGeomMean t c d) ≤
      (1 - s) * CStarAlgebra.thompsonDist a c + s * CStarAlgebra.thompsonDist b d +
        |s - t| * CStarAlgebra.thompsonDist c d := by
  have h1 := thompsonDist_metricGeomMean_fixed_t hs ha hb hc hd
  have h2 := thompsonDist_metricGeomMean_param s t hc hd
  have htri := CStarAlgebra.thompsonDist_triangle (metricGeomMean_isStrictlyPositive s ha hb)
    (metricGeomMean_isStrictlyPositive s hc hd) (metricGeomMean_isStrictlyPositive t hc hd)
  linarith

/-- Joint Thompson-metric continuity of `[0, 1] × P × P → P`, `(t, A, B) ↦ A #_t B`. -/
theorem continuous_metricGeomMean_Icc :
    Continuous (fun p : Icc (0 : ℝ) 1 × ThompsonPoint A × ThompsonPoint A ↦
      (⟨metricGeomMean p.1.1 p.2.1.val p.2.2.val,
        metricGeomMean_isStrictlyPositive p.1.1 p.2.1.pos p.2.2.pos⟩ : ThompsonPoint A)) := by
  rw [Metric.continuous_iff]
  intro ⟨s, a, b⟩ ε hε
  let d₀ := max (CStarAlgebra.thompsonDist a.val b.val) 1
  have hd₀ : 0 < d₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ := min (ε / (3 * d₀)) (ε / 3)
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (by linarith)
  refine ⟨δ, hδ, fun ⟨t, c, d⟩ hdist ↦ ?_⟩
  simp only [Prod.dist_eq, Subtype.dist_eq, ThompsonPoint.dist_eq, Real.dist_eq] at hdist
  have hts : |t.1 - s.1| < δ := (max_lt_iff.mp hdist).1
  have hca : CStarAlgebra.thompsonDist c.val a.val < δ :=
    (max_lt_iff.mp (max_lt_iff.mp hdist).2).1
  have hdb : CStarAlgebra.thompsonDist d.val b.val < δ :=
    (max_lt_iff.mp (max_lt_iff.mp hdist).2).2
  have hac : CStarAlgebra.thompsonDist a.val c.val < ε / 3 := by
    rw [CStarAlgebra.thompsonDist_comm a.pos c.pos]
    exact hca.trans_le (min_le_right _ _)
  have hbd : CStarAlgebra.thompsonDist b.val d.val < ε / 3 := by
    rw [CStarAlgebra.thompsonDist_comm b.pos d.pos]
    exact hdb.trans_le (min_le_right _ _)
  rw [ThompsonPoint.dist_eq]
  dsimp only
  have hbound := thompsonDist_metricGeomMean_le_right s.2 t.2 a.pos b.pos c.pos d.pos
  rw [CStarAlgebra.thompsonDist_comm (metricGeomMean_isStrictlyPositive t.1 c.pos d.pos)
    (metricGeomMean_isStrictlyPositive s.1 a.pos b.pos)]
  have h1 : (1 - t.1) * CStarAlgebra.thompsonDist a.val c.val < ε / 3 := by
    calc (1 - t.1) * CStarAlgebra.thompsonDist a.val c.val
        ≤ 1 * CStarAlgebra.thompsonDist a.val c.val :=
          mul_le_mul_of_nonneg_right (by linarith [t.2.1]) (CStarAlgebra.thompsonDist_nonneg _ _)
      _ < ε / 3 := by linarith
  have h2 : t.1 * CStarAlgebra.thompsonDist b.val d.val < ε / 3 := by
    calc t.1 * CStarAlgebra.thompsonDist b.val d.val
        ≤ 1 * CStarAlgebra.thompsonDist b.val d.val :=
          mul_le_mul_of_nonneg_right t.2.2 (CStarAlgebra.thompsonDist_nonneg _ _)
      _ < ε / 3 := by linarith
  have h3 : |s.1 - t.1| * CStarAlgebra.thompsonDist a.val b.val < ε / 3 := by
    have hst : |s.1 - t.1| < ε / (3 * d₀) := by
      rw [abs_sub_comm]; exact hts.trans_le (min_le_left _ _)
    calc |s.1 - t.1| * CStarAlgebra.thompsonDist a.val b.val
        ≤ |s.1 - t.1| * d₀ := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
      _ < (ε / (3 * d₀)) * d₀ := mul_lt_mul_of_pos_right hst hd₀
      _ = ε / 3 := by field_simp [hd₀.ne']
  linarith

/-- **Erratum 1**: Literal `\eqref{E:continuity}` in `main.tex:167` fails on `P₁` at
`A = 1`, `B = 2`, `C = 1`, `D = 1`, `s = 1`, `t = 0`. -/
theorem not_literal_eq_continuity :
    ¬ ∀ (A : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
      (a b c d : A), IsStrictlyPositive a → IsStrictlyPositive b →
      IsStrictlyPositive c → IsStrictlyPositive d →
      ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
        CStarAlgebra.thompsonDist (metricGeomMean s a b) (metricGeomMean t c d) ≤
          (1 - t) * CStarAlgebra.thompsonDist a c + t * CStarAlgebra.thompsonDist b d +
            |s - t| * CStarAlgebra.thompsonDist c d := by
  intro hall
  let a : Matrix (Fin 1) (Fin 1) ℂ := 1
  let b : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have ha : IsStrictlyPositive a := isStrictlyPositive_one
  have hb : IsStrictlyPositive b := isStrictlyPositive_smul two_pos isStrictlyPositive_one
  have h := hall (Matrix (Fin 1) (Fin 1) ℂ) a b a a ha hb ha ha 1 0
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rw [metricGeomMean_one ha hb, metricGeomMean_zero ha ha,
    CStarAlgebra.thompsonDist_comm hb ha,
    CStarAlgebra.thompsonDist_self ha, CStarAlgebra.thompsonDist_one_left,
    show b = algebraMap ℝ (Matrix (Fin 1) (Fin 1) ℂ) 2 from (Algebra.algebraMap_eq_smul_one 2).symm,
    CFC.log_algebraMap, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one,
    Real.norm_of_nonneg (Real.log_pos (by norm_num)).le] at h
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end ArithmeticAndMetricMeans

end Papers.arxiv_2407_07438
