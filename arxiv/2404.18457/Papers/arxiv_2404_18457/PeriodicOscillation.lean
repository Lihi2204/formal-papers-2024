module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios E. Tzavaras, "Sustained
   Oscillations in Hyperbolic–Parabolic Systems", arXiv:2404.18457,
   https://arxiv.org/abs/2404.18457, DOI: https://doi.org/10.1007/s00205-024-01999-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Two-State Oscillations, Riemann–Lebesgue Lemma, and Integration by Parts

Shared oscillation and weak-form primitives for `arXiv:2404.18457`:
- 1-periodic two-state step function `periodicStep θ a b` and its piecewise-affine
  primitive `periodicPrimitive θ a b`,
- exact integral representation, uniform `O(1/n)` approximation bound, and strong `L²`
  convergence of rescaled primitives,
- general asymmetric periodic Riemann–Lebesgue weak-$\star$ convergence in 1D and on
  spacetime rectangles `Q = (1, 2) × (-1, 1)`,
- canonical two-state Young measure `twoStateMeasure θ a b` using
  `MeasureTheory.IsYoungMeasure` and `MeasureTheory.youngPairing`,
- integration-by-parts identities for compactly supported `C¹` test functions.
-/

public section

namespace Papers.arxiv_2404_18457

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### 1. Periodic Two-State Step Function and Primitive -/

/-- The 1-periodic two-state step function taking value `a` when `Int.fract x < θ` and `b`
otherwise. -/
noncomputable def periodicStep (θ a b x : ℝ) : ℝ :=
  if Int.fract x < θ then a else b

/-- Definitional evaluation formula for `periodicStep`. -/
@[simp] theorem periodicStep_apply (θ a b x : ℝ) :
    periodicStep θ a b x = if Int.fract x < θ then a else b := by
  rfl

/-- `periodicStep θ a b` is `1`-periodic. -/
theorem periodicStep_add_one (θ a b x : ℝ) :
    periodicStep θ a b (x + 1) = periodicStep θ a b x := by
  simp [periodicStep, Int.fract_add_one]

/-- `periodicStep θ a b` is invariant under integer translations. -/
theorem periodicStep_add_int (θ a b x : ℝ) (k : ℤ) :
    periodicStep θ a b (x + k) = periodicStep θ a b x := by
  simp [periodicStep, Int.fract_add_intCast]

/-- On each open subinterval `(k, k + θ)` (with `θ ≤ 1`), `periodicStep θ a b` equals `a`. -/
theorem periodicStep_eq_left {θ a b x : ℝ} {k : ℤ} (hθ : θ ≤ 1)
    (h1 : (k : ℝ) < x) (h2 : x < k + θ) : periodicStep θ a b x = a := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨le_of_lt h1, by linarith⟩
  have hfr : Int.fract x = x - k := by rw [Int.fract, hfl]
  simp only [periodicStep_apply, hfr, show x - k < θ by linarith, ↓reduceIte]

/-- On each open subinterval `(k + θ, k + 1)` (with `0 ≤ θ`), `periodicStep θ a b` equals `b`. -/
theorem periodicStep_eq_right {θ a b x : ℝ} {k : ℤ} (hθ : 0 ≤ θ)
    (h1 : (k : ℝ) + θ < x) (h2 : x < k + 1) : periodicStep θ a b x = b := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, h2⟩
  have hfr : Int.fract x = x - k := by rw [Int.fract, hfl]
  simp only [periodicStep_apply, hfr, show ¬(x - k < θ) by linarith, ↓reduceIte]

/-- `periodicStep θ a b` is Borel measurable. -/
theorem measurable_periodicStep (θ a b : ℝ) : Measurable (periodicStep θ a b) :=
  Measurable.ite (measurable_id.fract measurableSet_Iio) measurable_const measurable_const

/-- `periodicStep θ a b` is strongly measurable. -/
theorem stronglyMeasurable_periodicStep (θ a b : ℝ) : StronglyMeasurable (periodicStep θ a b) :=
  (measurable_periodicStep θ a b).stronglyMeasurable

/-- Pointwise bound on `periodicStep θ a b`. -/
theorem abs_periodicStep_le (θ a b x : ℝ) : |periodicStep θ a b x| ≤ max |a| |b| := by
  rw [periodicStep_apply]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Composing any function `f` with `periodicStep θ a b` yields `periodicStep θ (f a) (f b)`. -/
theorem comp_periodicStep (f : ℝ → ℝ) (θ a b x : ℝ) :
    f (periodicStep θ a b x) = periodicStep θ (f a) (f b) x := by
  rw [periodicStep_apply, periodicStep_apply]
  split_ifs <;> rfl

/-- Exact affine decomposition of `periodicStep θ a b x` around its mean `θ a + (1 - θ) b`. -/
theorem periodicStep_eq_mean_add (θ a b x : ℝ) :
    periodicStep θ a b x =
      (θ * a + (1 - θ) * b) + (a - b) * (periodicStep θ 1 0 x - θ) := by
  simp only [periodicStep_apply]
  split_ifs <;> ring

/-- The continuous piecewise-affine primitive `∫_0^x periodicStep θ a b y dy`, with cell average
`c = θ * a + (1 - θ) * b`. -/
noncomputable def periodicPrimitive (θ a b x : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) * (θ * a + (1 - θ) * b) +
    if Int.fract x < θ then Int.fract x * a else θ * a + (Int.fract x - θ) * b

/-- Definitional evaluation formula for `periodicPrimitive`. -/
theorem periodicPrimitive_apply (θ a b x : ℝ) :
    periodicPrimitive θ a b x =
      (⌊x⌋ : ℝ) * (θ * a + (1 - θ) * b) +
        if Int.fract x < θ then Int.fract x * a else θ * a + (Int.fract x - θ) * b := by
  rfl

/-- `periodicPrimitive` vanishes at `0` for `0 < θ`. -/
@[simp] theorem periodicPrimitive_zero {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) :
    periodicPrimitive θ a b 0 = 0 := by
  simp [periodicPrimitive, hθ]

/-- Formula for `periodicPrimitive` on `[k, k + θ)` when `θ ≤ 1`. -/
theorem periodicPrimitive_eq_left {θ a b x : ℝ} {k : ℤ} (hθ : θ ≤ 1)
    (h1 : (k : ℝ) ≤ x) (h2 : x < k + θ) :
    periodicPrimitive θ a b x = k * (θ * a + (1 - θ) * b) + (x - k) * a := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨h1, by linarith⟩
  have hfr : Int.fract x = x - k := by rw [Int.fract, hfl]
  simp only [periodicPrimitive_apply, hfl, hfr, show x - k < θ by linarith, ↓reduceIte]

/-- Formula for `periodicPrimitive` on `[k + θ, k + 1)` when `0 ≤ θ`. -/
theorem periodicPrimitive_eq_right {θ a b x : ℝ} {k : ℤ} (hθ : 0 ≤ θ)
    (h1 : (k : ℝ) + θ ≤ x) (h2 : x < k + 1) :
    periodicPrimitive θ a b x =
      k * (θ * a + (1 - θ) * b) + θ * a + (x - k - θ) * b := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, h2⟩
  have hfr : Int.fract x = x - k := by rw [Int.fract, hfl]
  simp only [periodicPrimitive_apply, hfl, hfr, show ¬(x - k < θ) by linarith, ↓reduceIte]
  ring

/-- `periodicPrimitive` increases by `θ * a + (1 - θ) * b` over each unit shift. -/
theorem periodicPrimitive_add_one (θ a b x : ℝ) :
    periodicPrimitive θ a b (x + 1) = periodicPrimitive θ a b x + (θ * a + (1 - θ) * b) := by
  simp only [periodicPrimitive_apply, Int.floor_add_one, Int.fract_add_one, Int.cast_add,
    Int.cast_one]
  ring

/-- `periodicPrimitive` shifts by `k * (θ * a + (1 - θ) * b)` under integer translation `k`. -/
theorem periodicPrimitive_add_int (θ a b x : ℝ) (k : ℤ) :
    periodicPrimitive θ a b (x + k) =
      periodicPrimitive θ a b x + (k : ℝ) * (θ * a + (1 - θ) * b) := by
  simp only [periodicPrimitive_apply, Int.floor_add_intCast, Int.fract_add_intCast, Int.cast_add]
  ring

/-- Value of `periodicPrimitive` at integer points `k` when `0 < θ`. -/
theorem periodicPrimitive_int {θ : ℝ} (hθ : 0 < θ) (a b : ℝ) (k : ℤ) :
    periodicPrimitive θ a b k = (k : ℝ) * (θ * a + (1 - θ) * b) := by
  have h := periodicPrimitive_add_int θ a b 0 k
  simpa [periodicPrimitive_zero hθ] using h

/-- Value of `periodicPrimitive` at `k + θ` when `0 ≤ θ < 1`. -/
theorem periodicPrimitive_int_add_theta {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (a b : ℝ) (k : ℤ) :
    periodicPrimitive θ a b (k + θ) = (k : ℝ) * (θ * a + (1 - θ) * b) + θ * a := by
  rw [periodicPrimitive_eq_right hθ0 le_rfl (by linarith)]
  ring

/-- Uniform distance bound between `periodicPrimitive θ a b x` and its linear drift
`(θ * a + (1 - θ) * b) * x`. -/
theorem abs_periodicPrimitive_sub_linear_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a b x : ℝ) :
    |periodicPrimitive θ a b x - (θ * a + (1 - θ) * b) * x| ≤ |a - b| := by
  rw [periodicPrimitive_apply]
  set k : ℝ := (⌊x⌋ : ℝ)
  set r : ℝ := Int.fract x
  have hx : x = k + r := (Int.floor_add_fract x).symm
  have hr0 : 0 ≤ r := Int.fract_nonneg x
  have hr1 : r < 1 := Int.fract_lt_one x
  split_ifs with h
  · have hEq : k * (θ * a + (1 - θ) * b) + r * a - (θ * a + (1 - θ) * b) * x =
        r * (1 - θ) * (a - b) := by
      conv_lhs => rw [hx]
      ring
    rw [hEq, abs_mul, abs_mul]
    have h1 : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; linarith
    have h2 : |1 - θ| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h3 : |r| * |1 - θ| ≤ 1 := by nlinarith [abs_nonneg r, abs_nonneg (1 - θ)]
    nlinarith [abs_nonneg (a - b)]
  · have hEq : k * (θ * a + (1 - θ) * b) + (θ * a + (r - θ) * b) -
        (θ * a + (1 - θ) * b) * x = (1 - r) * θ * (a - b) := by
      conv_lhs => rw [hx]
      ring
    rw [hEq, abs_mul, abs_mul]
    have h1 : |1 - r| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : |θ| ≤ 1 := by rw [abs_of_nonneg hθ0]; linarith
    have h3 : |1 - r| * |θ| ≤ 1 := by nlinarith [abs_nonneg (1 - r), abs_nonneg θ]
    nlinarith [abs_nonneg (a - b)]

/-- Uniform `O(1/s)` bound for rescaled periodic primitives
`s⁻¹ * periodicPrimitive θ a b (s * x)` converging to `(θ * a + (1 - θ) * b) * x`. -/
theorem abs_rescaled_periodicPrimitive_sub_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {s : ℝ} (hs : 0 < s) (a b x : ℝ) :
    |s⁻¹ * periodicPrimitive θ a b (s * x) - (θ * a + (1 - θ) * b) * x| ≤ |a - b| / s := by
  have hEq : s⁻¹ * periodicPrimitive θ a b (s * x) - (θ * a + (1 - θ) * b) * x =
      (periodicPrimitive θ a b (s * x) - (θ * a + (1 - θ) * b) * (s * x)) / s := by
    field_simp
  rw [hEq, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right (abs_periodicPrimitive_sub_linear_le hθ0 hθ1 a b (s * x))
    (le_of_lt hs)

/-- `periodicPrimitive θ a b` is Lipschitz continuous with Lipschitz constant `max |a| |b|`. -/
theorem abs_periodicPrimitive_sub_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a b x y : ℝ) :
    |periodicPrimitive θ a b x - periodicPrimitive θ a b y| ≤ max |a| |b| * |x - y| := by
  have hcell : ∀ u v : ℝ, (⌊u⌋ : ℤ) = ⌊v⌋ →
      |periodicPrimitive θ a b u - periodicPrimitive θ a b v| ≤ max |a| |b| * |u - v| := by
    intro u v huv
    have hdu : u - v = Int.fract u - Int.fract v := by
      simp only [Int.fract, huv]; ring
    rw [periodicPrimitive_apply, periodicPrimitive_apply, huv, hdu]
    set ru := Int.fract u
    set rv := Int.fract v
    have hM : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    have haM : |a| ≤ max |a| |b| := le_max_left _ _
    have hbM : |b| ≤ max |a| |b| := le_max_right _ _
    split_ifs with hu hv hv
    · have hEq : (⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + ru * a -
          ((⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + rv * a) = a * (ru - rv) := by ring
      rw [hEq, abs_mul]
      exact mul_le_mul_of_nonneg_right haM (abs_nonneg _)
    · have hEq : (⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + ru * a -
          ((⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + (θ * a + (rv - θ) * b)) =
          a * (ru - θ) + b * (θ - rv) := by ring
      rw [hEq]
      have h1 : |a * (ru - θ) + b * (θ - rv)| ≤ |a| * |ru - θ| + |b| * |θ - rv| := by
        calc |a * (ru - θ) + b * (θ - rv)|
            ≤ |a * (ru - θ)| + |b * (θ - rv)| := abs_add_le _ _
          _ = |a| * |ru - θ| + |b| * |θ - rv| := by rw [abs_mul, abs_mul]
      have h2 : |ru - θ| = θ - ru := by rw [abs_of_neg (by linarith)]; ring
      have h3 : |θ - rv| = rv - θ := by rw [abs_of_nonpos (by linarith)]; ring
      have h4 : |ru - rv| = rv - ru := by rw [abs_of_neg (by linarith)]; ring
      rw [h2, h3] at h1
      rw [h4]
      nlinarith
    · have hEq : (⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + (θ * a + (ru - θ) * b) -
          ((⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + rv * a) =
          b * (ru - θ) + a * (θ - rv) := by ring
      rw [hEq]
      have h1 : |b * (ru - θ) + a * (θ - rv)| ≤ |b| * |ru - θ| + |a| * |θ - rv| := by
        calc |b * (ru - θ) + a * (θ - rv)|
            ≤ |b * (ru - θ)| + |a * (θ - rv)| := abs_add_le _ _
          _ = |b| * |ru - θ| + |a| * |θ - rv| := by rw [abs_mul, abs_mul]
      have h2 : |ru - θ| = ru - θ := abs_of_nonneg (by linarith)
      have h3 : |θ - rv| = θ - rv := abs_of_pos (by linarith)
      have h4 : |ru - rv| = ru - rv := abs_of_pos (by linarith)
      rw [h2, h3] at h1
      rw [h4]
      nlinarith
    · have hEq : (⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + (θ * a + (ru - θ) * b) -
          ((⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + (θ * a + (rv - θ) * b)) =
          b * (ru - rv) := by ring
      rw [hEq, abs_mul]
      exact mul_le_mul_of_nonneg_right hbM (abs_nonneg _)
  have hle : ∀ u v : ℝ, v ≤ u →
      |periodicPrimitive θ a b u - periodicPrimitive θ a b v| ≤ max |a| |b| * (u - v) := by
    intro u v hvu
    have hM : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
    have hfl_le : ⌊v⌋ ≤ ⌊u⌋ := Int.floor_mono hvu
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hfl_le)
    induction n generalizing u v with
    | zero =>
      have huv : ⌊u⌋ = ⌊v⌋ := by omega
      have h := hcell u v huv
      rwa [abs_of_nonneg (sub_nonneg.mpr hvu)] at h
    | succ m ih =>
      set z : ℝ := ((⌊v⌋ + 1 : ℤ) : ℝ)
      have hvz : v ≤ z := by
        have : v < (⌊v⌋ : ℝ) + 1 := Int.lt_floor_add_one v
        push_cast [z]; linarith
      have hzu : z ≤ u := by
        have h1 : (⌊v⌋ + 1 : ℤ) ≤ ⌊u⌋ := by omega
        have h2 : ((⌊v⌋ + 1 : ℤ) : ℝ) ≤ (⌊u⌋ : ℝ) := by exact_mod_cast h1
        exact le_trans h2 (Int.floor_le u)
      have hflz : ⌊z⌋ = ⌊v⌋ + 1 := by simp [z]
      have hstep1 : |periodicPrimitive θ a b z - periodicPrimitive θ a b v| ≤
          max |a| |b| * (z - v) := by
        have hz_eq : periodicPrimitive θ a b z =
            (⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + (θ * a + (1 - θ) * b) := by
          have hz1 : z = (⌊v⌋ : ℝ) + 1 := by push_cast [z]; ring
          rw [hz1, periodicPrimitive_add_one, periodicPrimitive_apply, Int.floor_intCast,
            Int.fract_intCast]
          split_ifs with h0
          · ring
          · have hθz : θ = 0 := le_antisymm (le_of_not_gt h0) hθ0
            simp [hθz]
        rw [hz_eq, periodicPrimitive_apply]
        set rv := Int.fract v
        have hrv0 : 0 ≤ rv := Int.fract_nonneg v
        have hrv1 : rv < 1 := Int.fract_lt_one v
        have hzv : z - v = 1 - rv := by
          have : v = (⌊v⌋ : ℝ) + rv := (Int.floor_add_fract v).symm
          push_cast [z]; linarith
        rw [hzv]
        have haM : |a| ≤ max |a| |b| := le_max_left _ _
        have hbM : |b| ≤ max |a| |b| := le_max_right _ _
        split_ifs with hv
        · have hEq : (⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + (θ * a + (1 - θ) * b) -
              ((⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + rv * a) =
              a * (θ - rv) + b * (1 - θ) := by ring
          rw [hEq]
          calc |a * (θ - rv) + b * (1 - θ)|
              ≤ |a * (θ - rv)| + |b * (1 - θ)| := abs_add_le _ _
            _ = |a| * (θ - rv) + |b| * (1 - θ) := by
                rw [abs_mul, abs_mul, abs_of_pos (show 0 < θ - rv by linarith),
                  abs_of_nonneg (show 0 ≤ 1 - θ by linarith)]
            _ ≤ max |a| |b| * (θ - rv) + max |a| |b| * (1 - θ) := by nlinarith
            _ = max |a| |b| * (1 - rv) := by ring
        · have hEq : (⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + (θ * a + (1 - θ) * b) -
              ((⌊v⌋ : ℝ) * (θ * a + (1 - θ) * b) + (θ * a + (rv - θ) * b)) =
              b * (1 - rv) := by ring
          rw [hEq, abs_mul, abs_of_pos (show 0 < 1 - rv by linarith)]
          exact mul_le_mul_of_nonneg_right hbM (by linarith)
      have hstep2 := ih u z hzu (Int.floor_mono hzu) (by omega)
      have htri : |periodicPrimitive θ a b u - periodicPrimitive θ a b v| ≤
          |periodicPrimitive θ a b u - periodicPrimitive θ a b z| +
            |periodicPrimitive θ a b z - periodicPrimitive θ a b v| := abs_sub_le _ _ _
      linarith
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hle x y h
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]; exact hle y x h

/-- `periodicPrimitive θ a b` is globally continuous when `0 ≤ θ ≤ 1`. -/
theorem continuous_periodicPrimitive {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a b : ℝ) :
    Continuous (periodicPrimitive θ a b) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set M := max |a| |b| + 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hlip := abs_periodicPrimitive_sub_le hθ0 hθ1 a b y x
  have hlt : max |a| |b| * |y - x| < M * (ε / M) := by
    have hM1 : max |a| |b| < M := by dsimp [M]; linarith
    have h1 : max |a| |b| * |y - x| ≤ M * |y - x| :=
      mul_le_mul_of_nonneg_right (le_of_lt hM1) (abs_nonneg _)
    have h2 : M * |y - x| < M * (ε / M) := mul_lt_mul_of_pos_left hy hM
    exact lt_of_le_of_lt h1 h2
  rw [mul_div_cancel₀ _ (ne_of_gt hM)] at hlt
  exact lt_of_le_of_lt hlip hlt

/-- On each open subinterval `(k, k + θ)` (with `θ ≤ 1`), `periodicPrimitive θ a b` has derivative
`a`. -/
theorem hasDerivAt_periodicPrimitive_left {θ a b x : ℝ} {k : ℤ} (hθ : θ ≤ 1)
    (h1 : (k : ℝ) < x) (h2 : x < k + θ) :
    HasDerivAt (periodicPrimitive θ a b) a x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ)) 1 x := (hasDerivAt_id x).sub_const (k : ℝ)
  have hlin : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * (θ * a + (1 - θ) * b) + (y - k) * a) a x := by
    simpa using (hsub.mul_const a).const_add ((k : ℝ) * (θ * a + (1 - θ) * b))
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  exact periodicPrimitive_eq_left hθ (le_of_lt hy.1) hy.2

/-- On each open subinterval `(k + θ, k + 1)` (with `0 ≤ θ`), `periodicPrimitive θ a b` has
derivative `b`. -/
theorem hasDerivAt_periodicPrimitive_right {θ a b x : ℝ} {k : ℤ} (hθ : 0 ≤ θ)
    (h1 : (k : ℝ) + θ < x) (h2 : x < k + 1) :
    HasDerivAt (periodicPrimitive θ a b) b x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - (k : ℝ) - θ) 1 x :=
    ((hasDerivAt_id x).sub_const (k : ℝ)).sub_const θ
  have hlin : HasDerivAt
      (fun y : ℝ ↦ (k : ℝ) * (θ * a + (1 - θ) * b) + θ * a + (y - k - θ) * b) b x := by
    simpa using (hsub.mul_const b).const_add ((k : ℝ) * (θ * a + (1 - θ) * b) + θ * a)
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h1 h2] with y hy
  exact periodicPrimitive_eq_right hθ (le_of_lt hy.1) hy.2

/-- `periodicStep θ a b` is interval-integrable on every interval `[u, v]`. -/
theorem intervalIntegrable_periodicStep (θ a b u v : ℝ) :
    IntervalIntegrable (periodicStep θ a b) volume u v := by
  have hbound : ∀ x, ‖periodicStep θ a b x‖ ≤ max |a| |b| := fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_periodicStep_le θ a b x
  exact IntervalIntegrable.mono_fun' intervalIntegrable_const
    (stronglyMeasurable_periodicStep θ a b).aestronglyMeasurable (.of_forall hbound)

/-- Exact integral representation `∫_u^v periodicStep θ a b y dy = periodicPrimitive θ a b v -
periodicPrimitive θ a b u` for `0 < θ < 1`. -/
theorem intervalIntegral_periodicStep {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a b u v : ℝ) :
    ∫ y in u..v, periodicStep θ a b y =
      periodicPrimitive θ a b v - periodicPrimitive θ a b u := by
  have hcell : ∀ (k : ℤ) (x : ℝ), (k : ℝ) ≤ x → x ≤ k + 1 →
      ∫ y in (k : ℝ)..x, periodicStep θ a b y =
        periodicPrimitive θ a b x - periodicPrimitive θ a b k := by
    intro k x h1 h2
    have hIoo_ae : ∀ (p q : ℝ) (hpq : p ≤ q) (c : ℝ),
        (∀ y ∈ Ioo p q, periodicStep θ a b y = c) →
        ∫ y in p..q, periodicStep θ a b y = (q - p) * c := by
      intro p q hpq c hval
      rw [intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo]
      calc ∫ y in Ioo p q, periodicStep θ a b y
          = ∫ _ in Ioo p q, c := setIntegral_congr_fun measurableSet_Ioo hval
        _ = (q - p) * c := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hpq)]
    rcases le_or_gt x (k + θ) with hx | hx
    · rw [hIoo_ae k x h1 a
        (fun y hy ↦ periodicStep_eq_left (le_of_lt hθ1) hy.1 (lt_of_lt_of_le hy.2 hx))]
      rw [periodicPrimitive_int hθ0]
      rcases lt_or_eq_of_le hx with hxlt | rfl
      · rw [periodicPrimitive_eq_left (le_of_lt hθ1) h1 hxlt]; ring
      · rw [periodicPrimitive_int_add_theta (le_of_lt hθ0) hθ1]; ring
    · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_periodicStep θ a b k (k + θ))
        (intervalIntegrable_periodicStep θ a b (k + θ) x)).symm
      rw [hsplit]
      have hL := hIoo_ae k (k + θ) (by linarith) a
        (fun y hy ↦ periodicStep_eq_left (le_of_lt hθ1) hy.1 hy.2)
      have hR := hIoo_ae (k + θ) x (le_of_lt hx) b
        (fun y hy ↦ periodicStep_eq_right (le_of_lt hθ0) hy.1 (lt_of_lt_of_le hy.2 h2))
      rw [hL, hR, periodicPrimitive_int hθ0]
      rcases lt_or_eq_of_le h2 with hxlt | rfl
      · rw [periodicPrimitive_eq_right (le_of_lt hθ0) (le_of_lt hx) hxlt]; ring
      · have hk1 : (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hk1, periodicPrimitive_int hθ0]; push_cast; ring
  have hzero : ∀ x : ℝ, ∫ y in (0 : ℝ)..x, periodicStep θ a b y = periodicPrimitive θ a b x := by
    intro x
    have hfloor : ∀ k : ℤ, ∫ y in (0 : ℝ)..(k : ℝ), periodicStep θ a b y =
        periodicPrimitive θ a b k := by
      intro k
      have hstep : ∀ m : ℤ, ∫ y in (m : ℝ)..((m + 1 : ℤ) : ℝ), periodicStep θ a b y =
          periodicPrimitive θ a b (m + 1 : ℤ) - periodicPrimitive θ a b m := fun m ↦
        hcell m ((m + 1 : ℤ) : ℝ) (by push_cast; linarith) (by push_cast; linarith)
      induction k using Int.induction_on with
      | zero => simp [periodicPrimitive_zero hθ0]
      | succ n ih =>
        have hadd := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_periodicStep θ a b 0 (n : ℤ))
          (intervalIntegrable_periodicStep θ a b (n : ℤ) ((n + 1 : ℤ) : ℝ))).symm
        push_cast at hadd ⊢
        rw [hadd]
        have h1 : ∫ y in (0 : ℝ)..(n : ℝ), periodicStep θ a b y =
            periodicPrimitive θ a b (n : ℤ) := by simpa using ih
        have h2 := hstep n
        push_cast at h1 h2
        linarith
      | pred n ih =>
        have hadd := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_periodicStep θ a b 0 (-(n : ℤ) - 1 : ℤ))
          (intervalIntegrable_periodicStep θ a b (-(n : ℤ) - 1 : ℤ) (-(n : ℤ) : ℝ)))
        have h2 := hstep (-(n : ℤ) - 1)
        have hcast : ((-(n : ℤ) - 1 + 1 : ℤ) : ℝ) = (-(n : ℤ) : ℝ) := by push_cast; ring
        rw [hcast] at h2
        have h1 : ∫ y in (0 : ℝ)..(-(n : ℤ) : ℝ), periodicStep θ a b y =
            periodicPrimitive θ a b (-(n : ℤ) : ℝ) := by simpa using ih
        push_cast at hadd h1 h2 ⊢
        linarith
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_periodicStep θ a b 0 (⌊x⌋ : ℝ))
      (intervalIntegrable_periodicStep θ a b (⌊x⌋ : ℝ) x)).symm
    rw [hsplit, hfloor ⌊x⌋, hcell ⌊x⌋ x (Int.floor_le x) (le_of_lt (Int.lt_floor_add_one x))]
    ring
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_periodicStep θ a b 0 u)
    (intervalIntegrable_periodicStep θ a b u v))
  rw [hzero u, hzero v] at hsplit
  linarith

/-- Specialized integral from `0` to `x` equals `periodicPrimitive θ a b x`. -/
theorem periodicPrimitive_eq_intervalIntegral {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (a b x : ℝ) :
    periodicPrimitive θ a b x = ∫ y in (0 : ℝ)..x, periodicStep θ a b y := by
  rw [intervalIntegral_periodicStep hθ0 hθ1, periodicPrimitive_zero hθ0, sub_zero]

/-! ### 2. Integration by Parts for Compactly Supported `C¹` Test Functions -/

/-- The integral of the derivative of a compactly supported `C¹` function on `ℝ` vanishes. -/
theorem integral_deriv_eq_zero_of_hasCompactSupport {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ x : ℝ, deriv φ x = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  have hφ_zero : ∀ x : ℝ, R < |x| → φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith
  set M := max R 0 + 1
  have hM0 : 0 < M := by dsimp [M]; linarith [le_max_right R 0]
  have hM : R < M := lt_of_le_of_lt (le_max_left R 0) (by dsimp [M]; linarith)
  have hsupp_deriv : ∀ x : ℝ, x ∉ Ioc (-M) M → deriv φ x = 0 := by
    intro x hx
    have hbig : R < |x| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hbig] with y hy
      exact hφ_zero y hy
    simpa using hev.deriv_eq
  calc ∫ x : ℝ, deriv φ x
      = ∫ x in Ioc (-M) M, deriv φ x := by
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Ioc (-M) M
        · simp [hx]
        · simp [hx, hsupp_deriv x hx]
    _ = ∫ x in (-M)..M, deriv φ x :=
        (intervalIntegral.integral_of_le (by linarith)).symm
    _ = φ M - φ (-M) :=
        intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hφ.differentiable one_ne_zero x)
          ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)
    _ = 0 := by
        rw [hφ_zero M (by rw [abs_of_pos hM0]; exact hM),
          hφ_zero (-M) (by rw [abs_neg, abs_of_pos hM0]; exact hM), sub_self]

/-- Integration by parts for `periodicPrimitive θ a b` (at frequency `c > 0`) against any
compactly supported `C¹` test function `φ : ℝ → ℝ`. -/
theorem integral_periodicPrimitive_mul_deriv {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {c : ℝ} (hc : 0 < c) (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    ∫ x : ℝ, (c⁻¹ * periodicPrimitive θ a b (c * x)) * deriv φ x =
      -∫ x : ℝ, periodicStep θ a b (c * x) * φ x := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 0 + 1
  have hM0 : 0 < M := by dsimp [M]; linarith [le_max_right R 0]
  have hM : R < M := lt_of_le_of_lt (le_max_left R 0) (by dsimp [M]; linarith)
  have hφ_zero : ∀ x : ℝ, R < |x| → φ x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith
  have hdφ_zero : ∀ x : ℝ, x ∉ Ioc (-M) M → deriv φ x = 0 := by
    intro x hx
    have hbig : R < |x| := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hbig] with y hy
      exact hφ_zero y hy
    simpa using hev.deriv_eq
  have hφ_zero_out : ∀ x : ℝ, x ∉ Ioc (-M) M → φ x = 0 := by
    intro x hx
    apply hφ_zero
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hLHS : ∫ x : ℝ, (c⁻¹ * periodicPrimitive θ a b (c * x)) * deriv φ x =
      ∫ x in Ioc (-M) M, (c⁻¹ * periodicPrimitive θ a b (c * x)) * deriv φ x := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc (-M) M <;> simp [hx, hdφ_zero]
  have hRHS : ∫ x : ℝ, periodicStep θ a b (c * x) * φ x =
      ∫ x in Ioc (-M) M, periodicStep θ a b (c * x) * φ x := by
    rw [← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioc (-M) M <;> simp [hx, hφ_zero_out]
  rw [hLHS, hRHS]
  have hφ_rep : ∀ x ∈ Ioc (-M) M, φ x = -∫ t in Ioc (-M) M,
      (if x ≤ t then (1 : ℝ) else 0) * deriv φ t := by
    intro x hx
    have h1 : ∫ t in Ioc (-M) M, (if x ≤ t then (1 : ℝ) else 0) * deriv φ t =
        ∫ t in Ioc x M, deriv φ t := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      have hne : ∀ᵐ t ∂volume, t ≠ x := by simp [ae_iff]
      filter_upwards [hne] with t ht
      by_cases h1' : t ∈ Ioc (-M) M <;> by_cases h2' : t ∈ Ioc x M
      · have hxt : x ≤ t := le_of_lt h2'.1
        simp [h1', h2', hxt]
      · have hnot : ¬(x ≤ t) := fun hle ↦ h2' ⟨lt_of_le_of_ne hle ht.symm, h1'.2⟩
        simp [h1', h2', hnot]
      · exfalso
        exact h1' ⟨lt_trans hx.1 h2'.1, h2'.2⟩
      · simp [h1', h2']
    rw [h1, ← intervalIntegral.integral_of_le hx.2,
      intervalIntegral.integral_deriv_eq_sub (fun y _ ↦ hφ.differentiable one_ne_zero y)
        ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _),
      hφ_zero M (by rw [abs_of_pos hM0]; exact hM)]
    ring
  have hprim_rep : ∀ t ∈ Ioc (-M) M,
      ∫ x in Ioc (-M) M, (if x ≤ t then (1 : ℝ) else 0) * periodicStep θ a b (c * x) =
        c⁻¹ * periodicPrimitive θ a b (c * t) - c⁻¹ * periodicPrimitive θ a b (c * (-M)) := by
    intro t ht
    have h1 : ∫ x in Ioc (-M) M, (if x ≤ t then (1 : ℝ) else 0) * periodicStep θ a b (c * x) =
        ∫ x in Ioc (-M) t, periodicStep θ a b (c * x) := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases h1' : x ∈ Ioc (-M) M <;> by_cases h2' : x ∈ Ioc (-M) t
      · simp [h1', h2', h2'.2]
      · have hnot : ¬(x ≤ t) := fun hle ↦ h2' ⟨h1'.1, hle⟩
        simp [h1', h2', hnot]
      · exfalso
        exact h1' ⟨h2'.1, le_trans h2'.2 ht.2⟩
      · simp [h1', h2']
    rw [h1, ← intervalIntegral.integral_of_le (le_of_lt ht.1),
      intervalIntegral.integral_comp_mul_left (f := periodicStep θ a b) (ne_of_gt hc),
      intervalIntegral_periodicStep hθ0 hθ1]
    simp [smul_eq_mul, mul_sub]
  set S := Ioc (-M) M
  set F : ℝ × ℝ → ℝ := fun p ↦
    (if p.1 ≤ p.2 then (1 : ℝ) else 0) * periodicStep θ a b (c * p.1) * deriv φ p.2
  have hF_int : Integrable F ((volume.restrict S).prod (volume.restrict S)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      (hφ.continuous_deriv le_rfl).continuousOn
    have hmeas : AEStronglyMeasurable F ((volume.restrict S).prod (volume.restrict S)) := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_le measurable_fst measurable_snd) measurable_const
          measurable_const
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ periodicStep θ a b (c * p.1)) :=
        (measurable_periodicStep θ a b).comp (measurable_const.mul measurable_fst)
      have hm3 : Measurable (fun p : ℝ × ℝ ↦ deriv φ p.2) :=
        (hφ.continuous_deriv le_rfl).measurable.comp measurable_snd
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
    have hfinS : IsFiniteMeasure (volume.restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine Integrable.mono' (integrable_const (max |a| |b| * max C 0)) hmeas ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
    simp only [F, norm_mul, Real.norm_eq_abs]
    have h1 : |if p.1 ≤ p.2 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |periodicStep θ a b (c * p.1)| ≤ max |a| |b| := abs_periodicStep_le _ _ _ _
    have h3 : |deriv φ p.2| ≤ max C 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hC p.2 ⟨le_of_lt hp.2.1, hp.2.2⟩)
        (le_max_left _ _)
    have h4 : |if p.1 ≤ p.2 then (1 : ℝ) else 0| * |periodicStep θ a b (c * p.1)| ≤
        1 * max |a| |b| := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    rw [one_mul] at h4
    exact mul_le_mul h4 h3 (abs_nonneg _) (le_trans (abs_nonneg a) (le_max_left _ _))
  have hfub : ∫ x in S, ∫ t in S, F (x, t) = ∫ t in S, ∫ x in S, F (x, t) :=
    integral_integral_swap hF_int
  have hleft : ∫ x in S, periodicStep θ a b (c * x) * φ x =
      -∫ x in S, ∫ t in S, F (x, t) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [hφ_rep x hx, mul_neg, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp only [F]; ring
  have hright : ∫ t in S, ∫ x in S, F (x, t) =
      ∫ t in S, (c⁻¹ * periodicPrimitive θ a b (c * t)) * deriv φ t := by
    have hconst_zero : ∫ t in S, (c⁻¹ * periodicPrimitive θ a b (c * (-M))) * deriv φ t = 0 := by
      rw [integral_const_mul]
      have h0 : ∫ t in S, deriv φ t = 0 := by
        rw [← intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_deriv_eq_sub (fun y _ ↦ hφ.differentiable one_ne_zero y)
            ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _),
          hφ_zero M (by rw [abs_of_pos hM0]; exact hM),
          hφ_zero (-M) (by rw [abs_neg, abs_of_pos hM0]; exact hM), sub_self]
      rw [h0, mul_zero]
    have hstep : ∫ t in S, ∫ x in S, F (x, t) =
        ∫ t in S, (c⁻¹ * periodicPrimitive θ a b (c * t) -
          c⁻¹ * periodicPrimitive θ a b (c * (-M))) * deriv φ t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hpull : ∫ x in S, F (x, t) =
          (∫ x in S, (if x ≤ t then (1 : ℝ) else 0) * periodicStep θ a b (c * x)) * deriv φ t := by
        rw [← integral_mul_const]
      rw [hpull, hprim_rep t ht]
    rw [hstep]
    have hint1 : IntegrableOn (fun t ↦ (c⁻¹ * periodicPrimitive θ a b (c * t)) * deriv φ t)
        S volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      exact ((continuous_const.mul ((continuous_periodicPrimitive (le_of_lt hθ0) (le_of_lt hθ1)
        a b).comp (continuous_const.mul continuous_id))).mul
        (hφ.continuous_deriv le_rfl)).continuousOn
    have hint2 : IntegrableOn (fun t ↦ (c⁻¹ * periodicPrimitive θ a b (c * (-M))) * deriv φ t)
        S volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      exact (continuous_const.mul (hφ.continuous_deriv le_rfl)).continuousOn
    have hsub : (fun t ↦ (c⁻¹ * periodicPrimitive θ a b (c * t) -
        c⁻¹ * periodicPrimitive θ a b (c * (-M))) * deriv φ t) =
        fun t ↦ (c⁻¹ * periodicPrimitive θ a b (c * t)) * deriv φ t -
          (c⁻¹ * periodicPrimitive θ a b (c * (-M))) * deriv φ t := by
      ext t; ring
    rw [hsub, integral_sub hint1 hint2, hconst_zero, sub_zero]
  rw [hleft, neg_neg, hfub, hright]

/-! ### 3. General Asymmetric Periodic Riemann–Lebesgue Lemma -/

/-- Multiplying an `L¹(ℝ)` function by `periodicStep θ a b (s * x)` preserves integrability. -/
theorem integrable_mul_periodicStep {ψ : ℝ → ℝ} (hψ : Integrable ψ volume)
    (θ a b s : ℝ) :
    Integrable (fun x ↦ ψ x * periodicStep θ a b (s * x)) volume := by
  have hm : Measurable (fun x : ℝ ↦ periodicStep θ a b (s * x)) :=
    (measurable_periodicStep θ a b).comp (measurable_const.mul measurable_id)
  refine (hψ.norm.const_mul (max |a| |b|)).mono'
    (hψ.aestronglyMeasurable.mul hm.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (periodicStep _ _ _ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_periodicStep_le _ _ _ _) (norm_nonneg _)

/-- **Asymmetric Periodic Riemann–Lebesgue Lemma (1D)**: for any `θ ∈ (0, 1)`, `c > 0`, and
`ψ ∈ L¹(ℝ)`, the rapidly oscillating periodic step functions `periodicStep θ a b ((n + 1) * c * x)`
converge weakly-$\star$ to their cell mean `θ * a + (1 - θ) * b`. -/
theorem tendsto_integral_mul_periodicStep {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {c : ℝ} (hc : 0 < c) (a b : ℝ) {ψ : ℝ → ℝ} (hψ : Integrable ψ volume) :
    Tendsto (fun n : ℕ ↦ ∫ x : ℝ, ψ x * periodicStep θ a b (((n : ℝ) + 1) * c * x))
      atTop (𝓝 (∫ x : ℝ, ψ x * (θ * a + (1 - θ) * b))) := by
  have hzero_mean : ∀ {φ : ℝ → ℝ}, Integrable φ volume →
      Tendsto (fun n : ℕ ↦ ∫ x : ℝ, φ x * (periodicStep θ 1 0 (((n : ℝ) + 1) * c * x) - θ))
        atTop (𝓝 0) := by
    intro φ hφ
    have hsmooth : ∀ {g : ℝ → ℝ}, HasCompactSupport g → ContDiff ℝ (⊤ : ℕ∞) g →
        Tendsto (fun n : ℕ ↦ ∫ x : ℝ, g x * (periodicStep θ 1 0 (((n : ℝ) + 1) * c * x) - θ))
          atTop (𝓝 0) := by
      intro g hgc hg
      have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
      have hdg_int : Integrable (deriv g) volume :=
        (hg1.continuous_deriv le_rfl).integrable_of_hasCompactSupport hgc.deriv
      have hbound : ∀ n : ℕ, ‖∫ x : ℝ, g x * (periodicStep θ 1 0 (((n : ℝ) + 1) * c * x) - θ)‖ ≤
          (1 / (((n : ℝ) + 1) * c)) * ∫ x : ℝ, ‖deriv g x‖ := by
        intro n
        set s : ℝ := ((n : ℝ) + 1) * c
        have hs : 0 < s := by positivity
        have hibp1 := integral_periodicPrimitive_mul_deriv hθ0 hθ1 hs 1 0 hg1 hgc
        have hibp2 : ∫ x : ℝ, (θ * x) * deriv g x = -∫ x : ℝ, θ * g x := by
          have h := integral_periodicPrimitive_mul_deriv hθ0 hθ1 hs θ θ hg1 hgc
          have hp : ∀ y : ℝ, periodicPrimitive θ θ θ y = θ * y := by
            intro y
            rw [periodicPrimitive_apply]
            have hy : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
            split_ifs
            · conv_rhs => rw [hy]
              ring
            · conv_rhs => rw [hy]
              ring
          have hst : ∀ y : ℝ, periodicStep θ θ θ y = θ := fun y ↦ by
            simp [periodicStep_apply]
          have hL : (fun x : ℝ ↦ (s⁻¹ * periodicPrimitive θ θ θ (s * x)) * deriv g x) =
              fun x : ℝ ↦ (θ * x) * deriv g x := by
            ext x; rw [hp]; field_simp
          have hR : (fun x : ℝ ↦ periodicStep θ θ θ (s * x) * g x) =
              fun x : ℝ ↦ θ * g x := by ext x; rw [hst]
          rwa [hL, hR] at h
        have hg_int : Integrable g volume :=
          hg1.continuous.integrable_of_hasCompactSupport hgc
        have hrew : ∫ x : ℝ, g x * (periodicStep θ 1 0 (s * x) - θ) =
            -(∫ x : ℝ, (s⁻¹ * periodicPrimitive θ 1 0 (s * x) - θ * x) * deriv g x) := by
          have h1 : ∫ x : ℝ, g x * (periodicStep θ 1 0 (s * x) - θ) =
              (∫ x : ℝ, periodicStep θ 1 0 (s * x) * g x) - ∫ x : ℝ, θ * g x := by
            rw [← integral_sub
              (by simpa [mul_comm] using integrable_mul_periodicStep hg_int θ 1 0 s)
              (hg_int.const_mul θ)]
            refine integral_congr_ae (.of_forall fun x ↦ by ring)
          have hint_a : Integrable (fun x ↦ (s⁻¹ * periodicPrimitive θ 1 0 (s * x)) * deriv g x)
              volume :=
            ((continuous_const.mul ((continuous_periodicPrimitive (le_of_lt hθ0) (le_of_lt hθ1)
              1 0).comp (continuous_const.mul continuous_id))).mul
              (hg1.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
              hgc.deriv.mul_left
          have hint_b : Integrable (fun x ↦ (θ * x) * deriv g x) volume :=
            ((continuous_const.mul continuous_id).mul
              (hg1.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
              hgc.deriv.mul_left
          have h2 : ∫ x : ℝ, (s⁻¹ * periodicPrimitive θ 1 0 (s * x) - θ * x) * deriv g x =
              (∫ x : ℝ, (s⁻¹ * periodicPrimitive θ 1 0 (s * x)) * deriv g x) -
                ∫ x : ℝ, (θ * x) * deriv g x := by
            rw [← integral_sub hint_a hint_b]
            refine integral_congr_ae (.of_forall fun x ↦ by ring)
          rw [h1, h2, hibp1, hibp2]; ring
        rw [hrew, norm_neg]
        calc ‖∫ x : ℝ, (s⁻¹ * periodicPrimitive θ 1 0 (s * x) - θ * x) * deriv g x‖
            ≤ ∫ x : ℝ, ‖(s⁻¹ * periodicPrimitive θ 1 0 (s * x) - θ * x) * deriv g x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x : ℝ, (1 / s) * ‖deriv g x‖ := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                (hdg_int.norm.const_mul (1 / s)) (.of_forall fun x ↦ ?_)
              dsimp only
              rw [norm_mul, Real.norm_eq_abs]
              have hb := abs_rescaled_periodicPrimitive_sub_le (le_of_lt hθ0) (le_of_lt hθ1)
                hs 1 0 x
              simp only [mul_one, mul_zero, add_zero, sub_zero, abs_one] at hb
              exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
          _ = (1 / s) * ∫ x : ℝ, ‖deriv g x‖ := integral_const_mul _ _
      refine squeeze_zero_norm hbound ?_
      have hdiv : Tendsto (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * c)) * ∫ x : ℝ, ‖deriv g x‖)
          atTop (𝓝 (0 * ∫ x : ℝ, ‖deriv g x‖)) := by
        have h1 : (fun n : ℕ ↦ (1 / (((n : ℝ) + 1) * c)) * ∫ x : ℝ, ‖deriv g x‖) =
            fun n : ℕ ↦ (c⁻¹ * (1 / ((n : ℝ) + 1))) * ∫ x : ℝ, ‖deriv g x‖ := by
          ext n; field_simp
        rw [h1]
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c⁻¹).mul_const
          (∫ x : ℝ, ‖deriv g x‖)
      simpa using hdiv
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem : MemLp φ 1 volume := (memLp_one_iff_integrable).2 hφ
    obtain ⟨g, hgc, hg, hdiff⟩ := hmem.exist_eLpNorm_sub_le (by simp) le_rfl (ε := ε / 2)
      (by linarith)
    have hglim := Metric.tendsto_atTop.mp (hsmooth hgc hg) (ε / 2) (by linarith)
    obtain ⟨N, hN⟩ := hglim
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    set s : ℝ := ((n : ℝ) + 1) * c
    have hg_int : Integrable g volume :=
      hg.continuous.integrable_of_hasCompactSupport hgc
    have hsub_int : Integrable (fun x ↦ (φ x - g x) * (periodicStep θ 1 0 (s * x) - θ))
        volume := by
      have h1 := integrable_mul_periodicStep (hφ.sub hg_int) θ 1 0 s
      have h2 := (hφ.sub hg_int).mul_const θ
      exact (h1.sub h2).congr (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hgi_int : Integrable (fun x ↦ g x * (periodicStep θ 1 0 (s * x) - θ)) volume :=
      ((integrable_mul_periodicStep hg_int θ 1 0 s).sub (hg_int.mul_const θ)).congr
        (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsplit : ∫ x : ℝ, φ x * (periodicStep θ 1 0 (s * x) - θ) =
        (∫ x : ℝ, (φ x - g x) * (periodicStep θ 1 0 (s * x) - θ)) +
          ∫ x : ℝ, g x * (periodicStep θ 1 0 (s * x) - θ) := by
      rw [← integral_add hsub_int hgi_int]
      refine integral_congr_ae (.of_forall fun x ↦ by ring)
    have hstep_le : ∀ x, |periodicStep θ 1 0 (s * x) - θ| ≤ 1 := by
      intro x; rw [periodicStep_apply]; split_ifs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [zero_sub, abs_neg, abs_of_pos hθ0]; linarith
    have hnorm_sub : |∫ x : ℝ, (φ x - g x) * (periodicStep θ 1 0 (s * x) - θ)| ≤ ε / 2 := by
      calc |∫ x : ℝ, (φ x - g x) * (periodicStep θ 1 0 (s * x) - θ)|
          = ‖∫ x : ℝ, (φ x - g x) * (periodicStep θ 1 0 (s * x) - θ)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ x : ℝ, ‖(φ x - g x) * (periodicStep θ 1 0 (s * x) - θ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, ‖(φ - g) x‖ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (hφ.sub hg_int).norm (.of_forall fun x ↦ ?_)
            dsimp only [Pi.sub_apply]
            rw [norm_mul, Real.norm_eq_abs (periodicStep _ _ _ _ - θ)]
            calc ‖φ x - g x‖ * |periodicStep θ 1 0 (s * x) - θ|
                ≤ ‖φ x - g x‖ * 1 := mul_le_mul_of_nonneg_left (hstep_le x) (norm_nonneg _)
              _ = ‖φ x - g x‖ := mul_one _
        _ = (eLpNorm (φ - g) 1 volume).toReal := by
            rw [eLpNorm_one_eq_lintegral_eNorm (hφ.sub hg_int).aestronglyMeasurable]
            exact integral_norm_eq_lintegral_eNorm (hφ.sub hg_int).aestronglyMeasurable
        _ ≤ (ENNReal.ofReal (ε / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff
        _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
    have hgN := hN n hn
    rw [Real.dist_eq, sub_zero] at hgN
    rw [hsplit]
    calc |(∫ x : ℝ, (φ x - g x) * (periodicStep θ 1 0 (s * x) - θ)) +
            ∫ x : ℝ, g x * (periodicStep θ 1 0 (s * x) - θ)|
        ≤ |∫ x : ℝ, (φ x - g x) * (periodicStep θ 1 0 (s * x) - θ)| +
            |∫ x : ℝ, g x * (periodicStep θ 1 0 (s * x) - θ)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnorm_sub hgN
      _ = ε := add_halves ε
  have hlim := tendsto_const_nhds (x := ∫ x : ℝ, ψ x * (θ * a + (1 - θ) * b)) |>.add
    ((hzero_mean hψ).const_mul (a - b))
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  set s : ℝ := ((n : ℝ) + 1) * c
  have h1 : Integrable (fun x ↦ ψ x * (θ * a + (1 - θ) * b)) volume := hψ.mul_const _
  have h2 : Integrable (fun x ↦ (a - b) * (ψ x * (periodicStep θ 1 0 (s * x) - θ))) volume :=
    (((integrable_mul_periodicStep hψ θ 1 0 s).sub (hψ.mul_const θ)).congr
      (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)).const_mul _
  rw [← integral_const_mul, ← integral_add h1 h2]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [periodicStep_eq_mean_add θ a b (s * x)]
  ring

/-- 1D set-integral form of the asymmetric periodic Riemann–Lebesgue lemma over any measurable
subset `s ⊆ ℝ`. -/
theorem tendsto_setIntegral_mul_periodicStep {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {c : ℝ} (hc : 0 < c) (a b : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ s volume) :
    Tendsto (fun n : ℕ ↦ ∫ x in s, ψ x * periodicStep θ a b (((n : ℝ) + 1) * c * x))
      atTop (𝓝 (∫ x in s, ψ x * (θ * a + (1 - θ) * b))) := by
  have h := tendsto_integral_mul_periodicStep hθ0 hθ1 hc a b (hψ.integrable_indicator hs)
  have hR : ∫ x : ℝ, s.indicator ψ x * (θ * a + (1 - θ) * b) =
      ∫ x in s, ψ x * (θ * a + (1 - θ) * b) := by
    rw [← integral_indicator hs]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hR] at h
  refine h.congr fun n ↦ ?_
  rw [← integral_indicator hs]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [hx]

/-- **2D Spacetime Asymmetric Periodic Riemann–Lebesgue Lemma**: on `I ×ˢ J ⊆ ℝ × ℝ`, if
`a t, b t` are uniformly bounded on `I` and `c t > 0` on `I`, then for every `ψ ∈ L¹(I ×ˢ J)`,
`∫_{(t,x) ∈ I ×ˢ J} ψ(t,x) * periodicStep θ (a t) (b t) ((n + 1) * c t * x)` converges to
`∫_{(t,x) ∈ I ×ˢ J} ψ(t,x) * (θ * a t + (1 - θ) * b t)`. -/
theorem tendsto_setIntegral_prod_mul_periodicStep {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    {a b c : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) (hc_meas : Measurable c)
    (hc_pos : ∀ t ∈ I, 0 < c t)
    {M : ℝ} (hM_a : ∀ t ∈ I, |a t| ≤ M) (hM_b : ∀ t ∈ I, |b t| ≤ M)
    {ψ : ℝ × ℝ → ℝ} (hψ : IntegrableOn ψ (I ×ˢ J) (volume.prod volume)) :
    Tendsto
      (fun n : ℕ ↦
        ∫ p in I ×ˢ J, ψ p * periodicStep θ (a p.1) (b p.1) (((n : ℝ) + 1) * c p.1 * p.2))
      atTop
      (𝓝 (∫ p in I ×ˢ J, ψ p * (θ * a p.1 + (1 - θ) * b p.1))) := by
  set M' := max M 0
  have hM'a : ∀ t ∈ I, |a t| ≤ M' := fun t ht ↦ le_trans (hM_a t ht) (le_max_left _ _)
  have hM'b : ∀ t ∈ I, |b t| ≤ M' := fun t ht ↦ le_trans (hM_b t ht) (le_max_left _ _)
  have hint_n : ∀ n : ℕ, IntegrableOn
      (fun p : ℝ × ℝ ↦ ψ p * periodicStep θ (a p.1) (b p.1) (((n : ℝ) + 1) * c p.1 * p.2))
      (I ×ˢ J) (volume.prod volume) := by
    intro n
    have hstep_meas : Measurable
        (fun p : ℝ × ℝ ↦ periodicStep θ (a p.1) (b p.1) (((n : ℝ) + 1) * c p.1 * p.2)) :=
      Measurable.ite
        ((((measurable_const.mul (hc_meas.comp measurable_fst)).mul measurable_snd).fract)
          measurableSet_Iio)
        (ha.comp measurable_fst) (hb.comp measurable_fst)
    refine (hψ.norm.const_mul M').mono'
      (hψ.aestronglyMeasurable.mul hstep_meas.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem (hI.prod hJ) fun p hp ↦ ?_
    rw [norm_mul, Real.norm_eq_abs (periodicStep _ _ _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (le_trans (abs_periodicStep_le _ _ _ _) (max_le (hM'a p.1 hp.1) (hM'b p.1 hp.1)))
      (norm_nonneg _)
  have hint_lim : IntegrableOn
      (fun p : ℝ × ℝ ↦ ψ p * (θ * a p.1 + (1 - θ) * b p.1))
      (I ×ˢ J) (volume.prod volume) := by
    have hmean_meas : Measurable (fun p : ℝ × ℝ ↦ θ * a p.1 + (1 - θ) * b p.1) :=
      (measurable_const.mul (ha.comp measurable_fst)).add
        (measurable_const.mul (hb.comp measurable_fst))
    refine (hψ.norm.const_mul M').mono'
      (hψ.aestronglyMeasurable.mul hmean_meas.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem (hI.prod hJ) fun p hp ↦ ?_
    rw [norm_mul, Real.norm_eq_abs (θ * _ + _), mul_comm]
    have hmean_le : |θ * a p.1 + (1 - θ) * b p.1| ≤ M' := by
      calc |θ * a p.1 + (1 - θ) * b p.1|
          ≤ |θ * a p.1| + |(1 - θ) * b p.1| := abs_add_le _ _
        _ = θ * |a p.1| + (1 - θ) * |b p.1| := by
            rw [abs_mul, abs_mul, abs_of_pos hθ0, abs_of_pos (by linarith : 0 < 1 - θ)]
        _ ≤ θ * M' + (1 - θ) * M' := by nlinarith [hM'a p.1 hp.1, hM'b p.1 hp.1]
        _ = M' := by ring
    exact mul_le_mul_of_nonneg_right hmean_le (norm_nonneg _)
  have hrew_n : ∀ n : ℕ,
      ∫ p in I ×ˢ J, ψ p * periodicStep θ (a p.1) (b p.1) (((n : ℝ) + 1) * c p.1 * p.2) =
        ∫ t in I, ∫ x in J, ψ (t, x) * periodicStep θ (a t) (b t) (((n : ℝ) + 1) * c t * x) :=
    fun n ↦ setIntegral_prod _ (hint_n n)
  have hrew_lim :
      ∫ p in I ×ˢ J, ψ p * (θ * a p.1 + (1 - θ) * b p.1) =
        ∫ t in I, ∫ x in J, ψ (t, x) * (θ * a t + (1 - θ) * b t) :=
    setIntegral_prod _ hint_lim
  simp_rw [hrew_n, hrew_lim]
  have hψ_prod : Integrable ψ ((volume.restrict I).prod (volume.restrict J)) := by
    rwa [Measure.prod_restrict]
  have hae_slice : ∀ᵐ t ∂(volume.restrict I), IntegrableOn (fun x ↦ ψ (t, x)) J volume :=
    hψ_prod.prod_right_ae
  have hdom : Integrable (fun t ↦ M' * ∫ x in J, ‖ψ (t, x)‖) (volume.restrict I) :=
    hψ_prod.norm.integral_prod_left.const_mul M'
  refine tendsto_integral_of_dominated_convergence (fun t ↦ M' * ∫ x in J, ‖ψ (t, x)‖)
    (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
  · have hn_prod : Integrable
        (fun p : ℝ × ℝ ↦ ψ p * periodicStep θ (a p.1) (b p.1) (((n : ℝ) + 1) * c p.1 * p.2))
        ((volume.restrict I).prod (volume.restrict J)) := by
      have h := hint_n n
      rwa [Measure.prod_restrict]
    exact hn_prod.integral_prod_left.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hI, hae_slice] with t ht hψt
    calc ‖∫ x in J, ψ (t, x) * periodicStep θ (a t) (b t) (((n : ℝ) + 1) * c t * x)‖
        ≤ ∫ x in J, ‖ψ (t, x) * periodicStep θ (a t) (b t) (((n : ℝ) + 1) * c t * x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in J, M' * ‖ψ (t, x)‖ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hψt.norm.const_mul M') (.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_mul, Real.norm_eq_abs (periodicStep _ _ _ _), mul_comm]
          exact mul_le_mul_of_nonneg_right
            (le_trans (abs_periodicStep_le _ _ _ _) (max_le (hM'a t ht) (hM'b t ht)))
            (norm_nonneg _)
      _ = M' * ∫ x in J, ‖ψ (t, x)‖ := integral_const_mul _ _
  · filter_upwards [ae_restrict_mem hI, hae_slice] with t ht hψt
    exact tendsto_setIntegral_mul_periodicStep hθ0 hθ1 (hc_pos t ht) (a t) (b t) hJ hψt

/-! ### 4. Canonical Two-State Young Measure -/

/-- The convex-combination two-state probability measure `θ δ_a + (1 - θ) δ_b` on `ℝ`, used to
represent the Young measure `ν = θ δ_{at} + (1 - θ) δ_{bt}` of sustained oscillations. -/
noncomputable def twoStateMeasure (θ a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal θ • Measure.dirac a + ENNReal.ofReal (1 - θ) • Measure.dirac b

/-- Definitional formula for `twoStateMeasure`. -/
theorem twoStateMeasure_def (θ a b : ℝ) :
    twoStateMeasure θ a b =
      ENNReal.ofReal θ • Measure.dirac a + ENNReal.ofReal (1 - θ) • Measure.dirac b := by
  rfl

/-- `twoStateMeasure θ a b` is a probability measure whenever `0 ≤ θ ≤ 1`. -/
theorem isProbabilityMeasure_twoStateMeasure {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (a b : ℝ) :
    IsProbabilityMeasure (twoStateMeasure θ a b) := by
  refine ⟨?_⟩
  simp only [twoStateMeasure_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one, ← ENNReal.ofReal_add hθ0 (show 0 ≤ 1 - θ by linarith), add_sub_cancel,
    ENNReal.ofReal_one]

/-- Pairing `twoStateMeasure θ a b` against any observable `φ : ℝ → ℝ` via
`MeasureTheory.youngPairing` yields `θ * φ a + (1 - θ) * φ b`. -/
@[simp] theorem youngPairing_twoStateMeasure {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a b : ℝ) (φ : ℝ → ℝ) :
    youngPairing (twoStateMeasure θ a b) φ = θ * φ a + (1 - θ) * φ b := by
  rw [twoStateMeasure_def, youngPairing_smul_add_smul ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    youngPairing_dirac, youngPairing_dirac,
    ENNReal.toReal_ofReal hθ0, ENNReal.toReal_ofReal (by linarith)]

/-- The barycenter of `twoStateMeasure θ a b` is `θ * a + (1 - θ) * b`. -/
@[simp] theorem measureBarycenter_twoStateMeasure {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a b : ℝ) :
    measureBarycenter (twoStateMeasure θ a b) = θ * a + (1 - θ) * b := by
  simp [measureBarycenter_real_eq_youngPairing, youngPairing_twoStateMeasure hθ0 hθ1]

/-- Any measurable pair of state maps `a b : α → ℝ` defines a canonical `IsYoungMeasure` via
`x ↦ twoStateMeasure θ (a x) (b x)`. -/
theorem isYoungMeasure_twoStateMeasure {α : Type*} [MeasurableSpace α]
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    IsYoungMeasure (fun x ↦ twoStateMeasure θ (a x) (b x)) := by
  rw [isYoungMeasure_iff]
  refine ⟨fun x ↦ isProbabilityMeasure_twoStateMeasure hθ0 hθ1 (a x) (b x), fun s hs ↦ ?_⟩
  have hfun : (fun x ↦ twoStateMeasure θ (a x) (b x) s) =
      fun x ↦ ENNReal.ofReal θ * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a x) +
        ENNReal.ofReal (1 - θ) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b x) := by
    ext x
    simp [twoStateMeasure_def, Measure.dirac_apply' _ hs, smul_eq_mul, Pi.one_def]
  rw [hfun]
  exact ((measurable_const.mul ((measurable_const.indicator hs).comp ha)).add
    (measurable_const.mul ((measurable_const.indicator hs).comp hb)))

end Papers.arxiv_2404_18457

end
