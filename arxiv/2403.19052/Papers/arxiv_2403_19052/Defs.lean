module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Orbital Boundary Labeling: Core Euclidean Geometry & COSA Model

Core mathematical definitions and Euclidean-to-polar geometry bridge for
*Boundary Labeling in a Circular Orbit* (`arXiv:2403.19052`, Section 1–2).

## Main definitions

* `Papers.arxiv_2403_19052.wrapAngle`: canonical angle representative in `[0, 2π)`.
* `Papers.arxiv_2403_19052.ccwDist`, `cwDist`, `arcDist`: directed and geodesic angular distances
  on the unit circle.
* `Papers.arxiv_2403_19052.polarPoint`: Euclidean plane point `d + r • (cos θ, sin θ)` in
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2403_19052.orbitalArc`, `leaderTrace`: genuine Euclidean curve traces of
  orbital-radial leaders (circular arc plus `segment ℝ`).
* `Papers.arxiv_2403_19052.CandidateMode`, `OrderMode`, `SizeMode`, `AnchorMode`,
  `OrbitalInstance`, `RawLabeling`, `IsValidLabeling`, `IsOptimalLabeling`: the full COSA
  problem space of Section 2.

## Main results

* `Papers.arxiv_2403_19052.polarPoint_injective`: polar coordinates `(r, θ) ∈ (0, ∞) × [0, 2π)`
  embed injectively into `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2403_19052.disjoint_leaderTrace_iff`: exact equivalence between Euclidean set
  disjointness of two orbital-radial leaders and the polar-coordinate non-crossing criterion.
* `Papers.arxiv_2403_19052.exists_nondegenerate_valid_labeling`: non-vacuity witness on a
  3-feature Euclidean disk with distinct radii.
-/

public section

namespace Papers.arxiv_2403_19052

open Real

/-- The plane `ℝ²` equipped with its standard Euclidean inner-product structure. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Two pi, shorthand for the full circle angle `2 * π`. -/
noncomputable abbrev twoPi : ℝ := 2 * Real.pi

/-- `twoPi` is strictly positive. -/
theorem twoPi_pos : 0 < twoPi := by
  unfold twoPi
  positivity

/-- `twoPi` is nonzero. -/
theorem twoPi_ne_zero : twoPi ≠ 0 := twoPi_pos.ne'

/-! ### Canonical angles in `[0, 2π)` and circular arcs -/

/-- Canonical representative of an angle `θ : ℝ` modulo `2π` in `[0, 2π)`. -/
noncomputable def wrapAngle (θ : ℝ) : ℝ :=
  θ - twoPi * ⌊θ / twoPi⌋

/-- `wrapAngle θ` is nonnegative. -/
theorem wrapAngle_nonneg (θ : ℝ) : 0 ≤ wrapAngle θ := by
  unfold wrapAngle
  have h := Int.floor_le (θ / twoPi)
  have hpos := twoPi_pos
  have h1 : (⌊θ / twoPi⌋ : ℝ) * twoPi ≤ θ := (le_div_iff₀ hpos).mp h
  linarith

/-- `wrapAngle θ` is strictly less than `2π`. -/
theorem wrapAngle_lt_twoPi (θ : ℝ) : wrapAngle θ < twoPi := by
  unfold wrapAngle
  have h := Int.lt_floor_add_one (θ / twoPi)
  have hpos := twoPi_pos
  have h1 : θ < ((⌊θ / twoPi⌋ : ℝ) + 1) * twoPi := (div_lt_iff₀ hpos).mp h
  linarith

/-- `wrapAngle θ` lies in `[0, 2π)`. -/
theorem wrapAngle_mem_Ico (θ : ℝ) : wrapAngle θ ∈ Set.Ico 0 twoPi :=
  ⟨wrapAngle_nonneg θ, wrapAngle_lt_twoPi θ⟩

/-- `wrapAngle` fixes angles already in `[0, 2π)`. -/
theorem wrapAngle_eq_self {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < twoPi) : wrapAngle θ = θ := by
  unfold wrapAngle
  have hpos := twoPi_pos
  have hdiv0 : 0 ≤ θ / twoPi := div_nonneg h0 hpos.le
  have hdiv1 : θ / twoPi < 1 := (div_lt_one hpos).mpr h1
  have hfl : ⌊θ / twoPi⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hdiv0, hdiv1⟩
  simp [hfl]

/-- `wrapAngle 0 = 0`. -/
@[simp]
theorem wrapAngle_zero : wrapAngle 0 = 0 :=
  wrapAngle_eq_self le_rfl twoPi_pos

/-- `wrapAngle` is idempotent. -/
@[simp]
theorem wrapAngle_wrapAngle (θ : ℝ) : wrapAngle (wrapAngle θ) = wrapAngle θ :=
  wrapAngle_eq_self (wrapAngle_nonneg θ) (wrapAngle_lt_twoPi θ)

/-- Adding an integer multiple of `2π` leaves `wrapAngle` unchanged. -/
theorem wrapAngle_add_int_mul (θ : ℝ) (k : ℤ) :
    wrapAngle (θ + k * twoPi) = wrapAngle θ := by
  unfold wrapAngle
  have hne := twoPi_ne_zero
  have hdiv : (θ + k * twoPi) / twoPi = θ / twoPi + k := by
    field_simp
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

/-- Adding `2π` leaves `wrapAngle` unchanged. -/
@[simp]
theorem wrapAngle_add_twoPi (θ : ℝ) : wrapAngle (θ + twoPi) = wrapAngle θ := by
  simpa using wrapAngle_add_int_mul θ 1

/-- Subtracting `2π` leaves `wrapAngle` unchanged. -/
@[simp]
theorem wrapAngle_sub_twoPi (θ : ℝ) : wrapAngle (θ - twoPi) = wrapAngle θ := by
  simpa [sub_eq_add_neg] using wrapAngle_add_int_mul θ (-1)

/-- Two angles have the same `wrapAngle` iff they differ by an integer multiple of `2π`. -/
theorem wrapAngle_eq_iff (a b : ℝ) :
    wrapAngle a = wrapAngle b ↔ ∃ k : ℤ, a - b = k * twoPi := by
  constructor
  · intro h
    unfold wrapAngle at h
    refine ⟨⌊a / twoPi⌋ - ⌊b / twoPi⌋, ?_⟩
    push_cast
    linarith
  · rintro ⟨k, hk⟩
    have ha : a = b + k * twoPi := by linarith
    rw [ha, wrapAngle_add_int_mul]

/-- `wrapAngle (a - b) = 0` iff `wrapAngle a = wrapAngle b`. -/
theorem wrapAngle_sub_eq_zero_iff (a b : ℝ) :
    wrapAngle (a - b) = 0 ↔ wrapAngle a = wrapAngle b := by
  rw [← wrapAngle_zero, wrapAngle_eq_iff, wrapAngle_eq_iff]
  simp only [sub_zero]

/-- `wrapAngle` absorbs a nested `wrapAngle` on the left of addition. -/
theorem wrapAngle_add_wrapAngle_left (a b : ℝ) :
    wrapAngle (wrapAngle a + b) = wrapAngle (a + b) := by
  rw [wrapAngle_eq_iff]
  refine ⟨-⌊a / twoPi⌋, ?_⟩
  unfold wrapAngle
  push_cast
  ring

/-- `wrapAngle` absorbs a nested `wrapAngle` on the right of addition. -/
theorem wrapAngle_add_wrapAngle_right (a b : ℝ) :
    wrapAngle (a + wrapAngle b) = wrapAngle (a + b) := by
  rw [add_comm, wrapAngle_add_wrapAngle_left, add_comm]

/-- `wrapAngle` absorbs a nested `wrapAngle` on the left of subtraction. -/
theorem wrapAngle_sub_wrapAngle_left (a b : ℝ) :
    wrapAngle (wrapAngle a - b) = wrapAngle (a - b) := by
  simpa [sub_eq_add_neg] using wrapAngle_add_wrapAngle_left a (-b)

/-- `wrapAngle` absorbs a nested `wrapAngle` on the right of subtraction. -/
theorem wrapAngle_sub_wrapAngle_right (a b : ℝ) :
    wrapAngle (a - wrapAngle b) = wrapAngle (a - b) := by
  rw [wrapAngle_eq_iff]
  refine ⟨⌊b / twoPi⌋, ?_⟩
  unfold wrapAngle
  ring

/-- Cosine is invariant under `wrapAngle`. -/
theorem cos_wrapAngle (θ : ℝ) : Real.cos (wrapAngle θ) = Real.cos θ := by
  unfold wrapAngle twoPi
  have h : θ - 2 * Real.pi * ↑⌊θ / (2 * Real.pi)⌋ =
      θ + (-⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi]

/-- Sine is invariant under `wrapAngle`. -/
theorem sin_wrapAngle (θ : ℝ) : Real.sin (wrapAngle θ) = Real.sin θ := by
  unfold wrapAngle twoPi
  have h : θ - 2 * Real.pi * ↑⌊θ / (2 * Real.pi)⌋ =
      θ + (-⌊θ / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_int_mul_two_pi]

/-- Equality of `(cos, sin)` characterizes equality modulo `2π`. -/
theorem cos_sin_eq_iff_wrapAngle_eq {a b : ℝ} :
    (Real.cos a = Real.cos b ∧ Real.sin a = Real.sin b) ↔ wrapAngle a = wrapAngle b := by
  constructor
  · rintro ⟨hc, hs⟩
    have hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      apply Complex.ext
      · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, hc]
      · simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, hs]
    rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
    have hre : a = b + k * twoPi := by
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero,
        zero_mul, Complex.mul_re] at him
      unfold twoPi
      linarith
    rw [hre, wrapAngle_add_int_mul]
  · intro h
    rw [← cos_wrapAngle a, ← cos_wrapAngle b, ← sin_wrapAngle a, ← sin_wrapAngle b, h]
    exact ⟨rfl, rfl⟩

/-- Counter-clockwise angular distance from `a` to `b`, in `[0, 2π)`. -/
noncomputable def ccwDist (a b : ℝ) : ℝ := wrapAngle (b - a)

/-- Clockwise angular distance from `a` to `b`, in `[0, 2π)`. -/
noncomputable def cwDist (a b : ℝ) : ℝ := wrapAngle (a - b)

/-- Geodesic (shorter) angular distance between `a` and `b` on the circle, in `[0, π]`. -/
noncomputable def arcDist (a b : ℝ) : ℝ := min (ccwDist a b) (cwDist a b)

/-- Counter-clockwise angular distance equals `wrapAngle (b - a)`. -/
theorem ccwDist_eq_wrapAngle (a b : ℝ) : ccwDist a b = wrapAngle (b - a) := by
  unfold ccwDist; rfl

/-- Clockwise angular distance equals `wrapAngle (a - b)`. -/
theorem cwDist_eq_wrapAngle (a b : ℝ) : cwDist a b = wrapAngle (a - b) := by
  unfold cwDist; rfl

/-- Geodesic angular distance equals `min (ccwDist a b) (cwDist a b)`. -/
theorem arcDist_eq_min (a b : ℝ) : arcDist a b = min (ccwDist a b) (cwDist a b) := by
  unfold arcDist; rfl

/-- `ccwDist` is nonnegative. -/
theorem ccwDist_nonneg (a b : ℝ) : 0 ≤ ccwDist a b := wrapAngle_nonneg _

/-- `ccwDist` is strictly less than `2π`. -/
theorem ccwDist_lt_twoPi (a b : ℝ) : ccwDist a b < twoPi := wrapAngle_lt_twoPi _

/-- `cwDist` is nonnegative. -/
theorem cwDist_nonneg (a b : ℝ) : 0 ≤ cwDist a b := wrapAngle_nonneg _

/-- `cwDist` is strictly less than `2π`. -/
theorem cwDist_lt_twoPi (a b : ℝ) : cwDist a b < twoPi := wrapAngle_lt_twoPi _

/-- `arcDist` is nonnegative. -/
theorem arcDist_nonneg (a b : ℝ) : 0 ≤ arcDist a b :=
  le_min (ccwDist_nonneg a b) (cwDist_nonneg a b)

/-- `ccwDist a a = 0`. -/
@[simp]
theorem ccwDist_self (a : ℝ) : ccwDist a a = 0 := by simp [ccwDist]

/-- `cwDist a a = 0`. -/
@[simp]
theorem cwDist_self (a : ℝ) : cwDist a a = 0 := by simp [cwDist]

/-- `arcDist a a = 0`. -/
@[simp]
theorem arcDist_self (a : ℝ) : arcDist a a = 0 := by simp [arcDist]

/-- Clockwise distance from `a` to `b` equals counter-clockwise distance from `b` to `a`. -/
theorem cwDist_eq_ccwDist_swap (a b : ℝ) : cwDist a b = ccwDist b a := by
  unfold cwDist ccwDist
  rfl

/-- Geodesic circular distance is symmetric. -/
theorem arcDist_comm (a b : ℝ) : arcDist a b = arcDist b a := by
  unfold arcDist
  rw [cwDist_eq_ccwDist_swap, min_comm]
  rfl

/-- `ccwDist a b = 0` iff `a` and `b` agree modulo `2π`. -/
theorem ccwDist_eq_zero_iff (a b : ℝ) : ccwDist a b = 0 ↔ wrapAngle a = wrapAngle b := by
  rw [ccwDist, wrapAngle_sub_eq_zero_iff, eq_comm]

/-- `cwDist a b = 0` iff `a` and `b` agree modulo `2π`. -/
theorem cwDist_eq_zero_iff (a b : ℝ) : cwDist a b = 0 ↔ wrapAngle a = wrapAngle b :=
  wrapAngle_sub_eq_zero_iff a b

/-- `arcDist a b = 0` iff `a` and `b` agree modulo `2π`. -/
theorem arcDist_eq_zero_iff (a b : ℝ) : arcDist a b = 0 ↔ wrapAngle a = wrapAngle b := by
  unfold arcDist
  rw [min_eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    · exact (ccwDist_eq_zero_iff a b).mp h
    · exact (cwDist_eq_zero_iff a b).mp h
  · intro h
    left
    have h1 := (ccwDist_eq_zero_iff a b).mpr h
    have h2 := (cwDist_eq_zero_iff a b).mpr h
    rw [h1, h2]
    exact ⟨rfl, le_rfl⟩

/-- For distinct angles modulo `2π`, counter-clockwise and clockwise distances sum to `2π`. -/
theorem ccwDist_add_cwDist {a b : ℝ} (hne : wrapAngle a ≠ wrapAngle b) :
    ccwDist a b + cwDist a b = twoPi := by
  have h1 : 0 < ccwDist a b := lt_of_le_of_ne (ccwDist_nonneg a b) (Ne.symm fun h =>
    hne ((ccwDist_eq_zero_iff a b).mp h))
  have h2 : ccwDist a b < twoPi := ccwDist_lt_twoPi a b
  have hsum : wrapAngle (ccwDist a b + cwDist a b) = 0 := by
    unfold ccwDist cwDist
    rw [wrapAngle_add_wrapAngle_left, wrapAngle_add_wrapAngle_right]
    ring_nf
    exact wrapAngle_zero
  have h3 : 0 < cwDist a b := lt_of_le_of_ne (cwDist_nonneg a b) (Ne.symm fun h =>
    hne ((cwDist_eq_zero_iff a b).mp h))
  have h4 : cwDist a b < twoPi := cwDist_lt_twoPi a b
  rw [← wrapAngle_zero, wrapAngle_eq_iff, sub_zero] at hsum
  rcases hsum with ⟨k, hk⟩
  have hpos := twoPi_pos
  have hk0 : (0 : ℝ) < k * twoPi := by linarith
  have hk2 : k * twoPi < 2 * twoPi := by linarith
  have hk_pos : (0 : ℤ) < k := by
    by_contra hle
    push Not at hle
    have : (k : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  have hk_lt : k < 2 := by
    by_contra hge
    push Not at hge
    have : (2 : ℝ) ≤ k := by exact_mod_cast hge
    nlinarith
  have hk1 : k = 1 := by omega
  subst hk1
  simpa using hk

/-- Geodesic circular distance is at most `π`. -/
theorem arcDist_le_pi (a b : ℝ) : arcDist a b ≤ Real.pi := by
  by_cases h : wrapAngle a = wrapAngle b
  · rw [(arcDist_eq_zero_iff a b).mpr h]
    exact Real.pi_pos.le
  · have hsum := ccwDist_add_cwDist h
    unfold arcDist twoPi at *
    by_cases hle : ccwDist a b ≤ cwDist a b
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right (le_of_not_ge hle)]; linarith

/-- Subadditivity of counter-clockwise angular distance. -/
theorem ccwDist_add_le (a b c : ℝ) : ccwDist a c ≤ ccwDist a b + ccwDist b c := by
  have h1 := ccwDist_nonneg a b
  have h2 := ccwDist_nonneg b c
  have h3 := ccwDist_lt_twoPi a b
  have h4 := ccwDist_lt_twoPi b c
  have hwrap : wrapAngle (ccwDist a b + ccwDist b c) = ccwDist a c := by
    unfold ccwDist
    rw [wrapAngle_add_wrapAngle_left, wrapAngle_add_wrapAngle_right]
    ring_nf
  by_cases hlt : ccwDist a b + ccwDist b c < twoPi
  · rw [← hwrap, wrapAngle_eq_self (by linarith) hlt]
  · push Not at hlt
    have hlt2 : ccwDist a b + ccwDist b c - twoPi < twoPi := by linarith
    have hnn : 0 ≤ ccwDist a b + ccwDist b c - twoPi := by linarith
    have heq : ccwDist a c = ccwDist a b + ccwDist b c - twoPi := by
      rw [← hwrap, ← wrapAngle_sub_twoPi, wrapAngle_eq_self hnn hlt2]
    linarith [twoPi_pos]

/-- Upper bound on `arcDist a b` when `b ≡ a ± δ (mod 2π)` for `δ ≥ 0`. -/
theorem arcDist_le_of_add {a b : ℝ} {δ : ℝ} (h0 : 0 ≤ δ)
    (h : wrapAngle b = wrapAngle (a + δ) ∨ wrapAngle b = wrapAngle (a - δ)) :
    arcDist a b ≤ δ := by
  rcases h with h | h
  · have hccw : ccwDist a b = wrapAngle δ := by
      unfold ccwDist
      rw [← wrapAngle_sub_wrapAngle_left, h, wrapAngle_sub_wrapAngle_left]
      ring_nf
    have hle : wrapAngle δ ≤ δ := by
      unfold wrapAngle
      have hfl : (0 : ℤ) ≤ ⌊δ / twoPi⌋ := Int.floor_nonneg.mpr (div_nonneg h0 twoPi_pos.le)
      have hflr : (0 : ℝ) ≤ (⌊δ / twoPi⌋ : ℝ) := by exact_mod_cast hfl
      nlinarith [twoPi_pos]
    exact (min_le_left _ _).trans (hccw.le.trans hle)
  · have hcw : cwDist a b = wrapAngle δ := by
      unfold cwDist
      rw [← wrapAngle_sub_wrapAngle_right, h, wrapAngle_sub_wrapAngle_right]
      ring_nf
    have hle : wrapAngle δ ≤ δ := by
      unfold wrapAngle
      have hfl : (0 : ℤ) ≤ ⌊δ / twoPi⌋ := Int.floor_nonneg.mpr (div_nonneg h0 twoPi_pos.le)
      have hflr : (0 : ℝ) ≤ (⌊δ / twoPi⌋ : ℝ) := by exact_mod_cast hfl
      nlinarith [twoPi_pos]
    exact (min_le_right _ _).trans (hcw.le.trans hle)

/-- Triangle inequality for geodesic circular distance `arcDist`. -/
theorem arcDist_triangle (a b c : ℝ) : arcDist a c ≤ arcDist a b + arcDist b c := by
  have hab : wrapAngle b = wrapAngle (a + arcDist a b) ∨
      wrapAngle b = wrapAngle (a - arcDist a b) := by
    unfold arcDist
    by_cases h : ccwDist a b ≤ cwDist a b
    · left
      rw [min_eq_left h, ccwDist, wrapAngle_add_wrapAngle_right]
      ring_nf
    · right
      rw [min_eq_right (le_of_not_ge h), cwDist, wrapAngle_sub_wrapAngle_right]
      ring_nf
  have hbc : wrapAngle c = wrapAngle (b + arcDist b c) ∨
      wrapAngle c = wrapAngle (b - arcDist b c) := by
    unfold arcDist
    by_cases h : ccwDist b c ≤ cwDist b c
    · left
      rw [min_eq_left h, ccwDist, wrapAngle_add_wrapAngle_right]
      ring_nf
    · right
      rw [min_eq_right (le_of_not_ge h), cwDist, wrapAngle_sub_wrapAngle_right]
      ring_nf
  have hnn1 := arcDist_nonneg a b
  have hnn2 := arcDist_nonneg b c
  rcases hab with hab | hab <;> rcases hbc with hbc | hbc
  · apply arcDist_le_of_add (by linarith)
    left
    rw [hbc, ← wrapAngle_add_wrapAngle_left, hab, wrapAngle_add_wrapAngle_left, add_assoc]
  · by_cases hle : arcDist b c ≤ arcDist a b
    · have hstep : arcDist a c ≤ arcDist a b - arcDist b c := by
        apply arcDist_le_of_add (by linarith)
        left
        rw [hbc, ← wrapAngle_sub_wrapAngle_left, hab, wrapAngle_sub_wrapAngle_left]
        ring_nf
      linarith
    · push Not at hle
      have hstep : arcDist a c ≤ arcDist b c - arcDist a b := by
        apply arcDist_le_of_add (by linarith)
        right
        rw [hbc, ← wrapAngle_sub_wrapAngle_left, hab, wrapAngle_sub_wrapAngle_left]
        ring_nf
      linarith
  · by_cases hle : arcDist b c ≤ arcDist a b
    · have hstep : arcDist a c ≤ arcDist a b - arcDist b c := by
        apply arcDist_le_of_add (by linarith)
        right
        rw [hbc, ← wrapAngle_add_wrapAngle_left, hab, wrapAngle_add_wrapAngle_left]
        ring_nf
      linarith
    · push Not at hle
      have hstep : arcDist a c ≤ arcDist b c - arcDist a b := by
        apply arcDist_le_of_add (by linarith)
        left
        rw [hbc, ← wrapAngle_add_wrapAngle_left, hab, wrapAngle_add_wrapAngle_left]
        ring_nf
      linarith
  · apply arcDist_le_of_add (by linarith)
    right
    rw [hbc, ← wrapAngle_sub_wrapAngle_left, hab, wrapAngle_sub_wrapAngle_left]
    ring_nf

/-- Direction of the orbital circular arc of an orbital-radial leader. -/
inductive Direction where
  /-- Counter-clockwise (increasing angle). -/
  | ccw
  /-- Clockwise (decreasing angle). -/
  | cw
  deriving DecidableEq, Repr

/-- Angular span in `[0, 2π)` when going from angle `a` to angle `b` in direction `dir`. -/
noncomputable def directedAngle (dir : Direction) (a b : ℝ) : ℝ :=
  match dir with
  | .ccw => ccwDist a b
  | .cw => cwDist a b

/-- Counter-clockwise specialization of `directedAngle`. -/
@[simp]
theorem directedAngle_ccw (a b : ℝ) : directedAngle .ccw a b = ccwDist a b := by
  unfold directedAngle; rfl

/-- Clockwise specialization of `directedAngle`. -/
@[simp]
theorem directedAngle_cw (a b : ℝ) : directedAngle .cw a b = cwDist a b := by
  unfold directedAngle; rfl

/-- `directedAngle` is nonnegative. -/
theorem directedAngle_nonneg (dir : Direction) (a b : ℝ) : 0 ≤ directedAngle dir a b := by
  cases dir <;> simp [directedAngle, ccwDist_nonneg, cwDist_nonneg]

/-- `directedAngle` is strictly less than `2π`. -/
theorem directedAngle_lt_twoPi (dir : Direction) (a b : ℝ) : directedAngle dir a b < twoPi := by
  cases dir <;> simp [directedAngle, ccwDist_lt_twoPi, cwDist_lt_twoPi]

/-- Geodesic circular distance is at most either directed angular distance. -/
theorem arcDist_le_directedAngle (dir : Direction) (a b : ℝ) :
    arcDist a b ≤ directedAngle dir a b := by
  cases dir
  · exact min_le_left _ _
  · exact min_le_right _ _

/-- Shorter direction from `a` to `b` on the circle. -/
noncomputable def shortestDir (a b : ℝ) : Direction :=
  if ccwDist a b ≤ cwDist a b then .ccw else .cw

/-- The directed angle in `shortestDir a b` equals `arcDist a b`. -/
theorem directedAngle_shortestDir (a b : ℝ) :
    directedAngle (shortestDir a b) a b = arcDist a b := by
  unfold shortestDir directedAngle arcDist
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- Predicate stating that angle `γ` lies on the closed circular arc starting at `a` in direction
`dir` with angular span `θ ∈ [0, 2π)`. -/
def onArc (dir : Direction) (a θ γ : ℝ) : Prop :=
  directedAngle dir a γ ≤ θ

/-- Characterization of `onArc` in terms of `directedAngle`. -/
theorem onArc_iff (dir : Direction) (a θ γ : ℝ) :
    onArc dir a θ γ ↔ directedAngle dir a γ ≤ θ := by
  unfold onArc; rfl

/-- The start angle `a` always lies on any nonnegative-span arc starting at `a`. -/
theorem onArc_start {dir : Direction} {a θ : ℝ} (hθ : 0 ≤ θ) : onArc dir a θ a := by
  cases dir <;> simp [onArc, directedAngle, hθ]

/-- The endpoint `b` lies on the arc from `a` to `b` of span `directedAngle dir a b`. -/
theorem onArc_end {dir : Direction} {a b : ℝ} :
    onArc dir a (directedAngle dir a b) b :=
  le_rfl

/-- Parametric characterization of `onArc` for angular spans `θ < 2π`. -/
theorem onArc_iff_exists {dir : Direction} {a θ γ : ℝ} (h1 : θ < twoPi) :
    onArc dir a θ γ ↔ ∃ t ∈ Set.Icc (0 : ℝ) θ,
      wrapAngle γ = wrapAngle (match dir with | .ccw => a + t | .cw => a - t) := by
  cases dir
  · constructor
    · intro h
      refine ⟨ccwDist a γ, ⟨ccwDist_nonneg a γ, h⟩, ?_⟩
      simp only [ccwDist, wrapAngle_add_wrapAngle_right]
      ring_nf
    · rintro ⟨t, ⟨ht0, htθ⟩, hγ⟩
      have ht_lt : t < twoPi := lt_of_le_of_lt htθ h1
      change ccwDist a γ ≤ θ
      unfold ccwDist
      rw [← wrapAngle_sub_wrapAngle_left, hγ, wrapAngle_sub_wrapAngle_left]
      have : a + t - a = t := by ring
      rw [this, wrapAngle_eq_self ht0 ht_lt]
      exact htθ
  · constructor
    · intro h
      refine ⟨cwDist a γ, ⟨cwDist_nonneg a γ, h⟩, ?_⟩
      simp only [cwDist, wrapAngle_sub_wrapAngle_right]
      ring_nf
    · rintro ⟨t, ⟨ht0, htθ⟩, hγ⟩
      have ht_lt : t < twoPi := lt_of_le_of_lt htθ h1
      change cwDist a γ ≤ θ
      unfold cwDist
      rw [← wrapAngle_sub_wrapAngle_right, hγ, wrapAngle_sub_wrapAngle_right]
      have : a - (a - t) = t := by ring
      rw [this, wrapAngle_eq_self ht0 ht_lt]
      exact htθ

/-! ### Genuine Euclidean plane geometry (`EuclideanSpace ℝ (Fin 2)`) -/

/-- The unit vector `(cos θ, sin θ)` in `Plane = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec (θ : ℝ) : Plane :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- The point at polar coordinates `(r, θ)` relative to center `center` in `Plane`. -/
noncomputable def polarPoint (center : Plane) (r θ : ℝ) : Plane :=
  center + r • unitVec θ

/-- Formula for `polarPoint center r θ`. -/
theorem polarPoint_eq (center : Plane) (r θ : ℝ) :
    polarPoint center r θ = center + r • unitVec θ := by
  unfold polarPoint
  rfl

/-- First coordinate of `unitVec θ` is `cos θ`. -/
theorem unitVec_apply_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := by
  unfold unitVec
  rfl

/-- Second coordinate of `unitVec θ` is `sin θ`. -/
theorem unitVec_apply_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := by
  unfold unitVec
  rfl

/-- `unitVec θ` has unit Euclidean norm. -/
theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, unitVec_apply_zero, unitVec_apply_one, Real.norm_eq_abs, sq_abs]
  rw [Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Euclidean distance from `polarPoint center r θ` to `center` equals `r` (for `r ≥ 0`). -/
theorem dist_polarPoint_center (center : Plane) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    dist (polarPoint center r θ) center = r := by
  rw [polarPoint, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr,
    norm_unitVec, mul_one]

/-- Polar coordinates `(r, θ) ∈ (0, ∞) × [0, 2π)` uniquely determine points in `Plane`. -/
theorem polarPoint_eq_iff {center : Plane} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {θ₁ θ₂ : ℝ} :
    polarPoint center r₁ θ₁ = polarPoint center r₂ θ₂ ↔
      r₁ = r₂ ∧ wrapAngle θ₁ = wrapAngle θ₂ := by
  constructor
  · intro h
    have hr : r₁ = r₂ := by
      have hd := congrArg (fun p => dist p center) h
      rwa [dist_polarPoint_center center hr₁.le, dist_polarPoint_center center hr₂.le] at hd
    subst hr
    have hu : unitVec θ₁ = unitVec θ₂ := by
      have h1 : r₁ • unitVec θ₁ = r₁ • unitVec θ₂ := add_left_cancel h
      exact smul_right_injective Plane hr₁.ne' h1
    have hc : Real.cos θ₁ = Real.cos θ₂ := congrFun (congrArg WithLp.ofLp hu) 0
    have hs : Real.sin θ₁ = Real.sin θ₂ := congrFun (congrArg WithLp.ofLp hu) 1
    exact ⟨rfl, cos_sin_eq_iff_wrapAngle_eq.mp ⟨hc, hs⟩⟩
  · rintro ⟨rfl, hθ⟩
    obtain ⟨hc, hs⟩ := cos_sin_eq_iff_wrapAngle_eq.mpr hθ
    have hu : unitVec θ₁ = unitVec θ₂ := by
      ext i
      fin_cases i
      · exact hc
      · exact hs
    rw [polarPoint, polarPoint, hu]

/-- `polarPoint` is invariant under `wrapAngle`. -/
theorem polarPoint_wrapAngle (center : Plane) (r θ : ℝ) :
    polarPoint center r (wrapAngle θ) = polarPoint center r θ := by
  have hu : unitVec (wrapAngle θ) = unitVec θ := by
    ext i
    fin_cases i
    · exact cos_wrapAngle θ
    · exact sin_wrapAngle θ
  rw [polarPoint, polarPoint, hu]

/-- Membership on a radial Euclidean segment `segment ℝ (r₁, ψ) (r₂, ψ)` corresponds to
radii `r ∈ [r₁, r₂]` at angle `ψ`. -/
theorem mem_segment_polarPoint_iff {center : Plane} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    {ψ : ℝ} {x : Plane} :
    x ∈ segment ℝ (polarPoint center r₁ ψ) (polarPoint center r₂ ψ) ↔
      ∃ r ∈ Set.Icc r₁ r₂, x = polarPoint center r ψ := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(1 - t) * r₁ + t * r₂, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    unfold polarPoint
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    by_cases heq : r₁ = r₂
    · subst heq
      have hr : r = r₁ := le_antisymm h2 h1
      subst hr
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [polarPoint]⟩
    · have hlt : r₁ < r₂ := lt_of_le_of_ne hle heq
      refine ⟨(r - r₁) / (r₂ - r₁),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      unfold polarPoint
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : r₂ - r₁ ≠ 0 := by linarith
      field_simp
      ring

/-- Genuine Euclidean orbital circular arc starting at `(r, φ)` in direction `dir` through
angular span `θ`. -/
def orbitalArc (center : Plane) (r φ : ℝ) (dir : Direction) (θ : ℝ) : Set Plane :=
  { x | ∃ t ∈ Set.Icc (0 : ℝ) θ,
      x = polarPoint center r (match dir with | .ccw => φ + t | .cw => φ - t) }

/-- Polar membership characterization for a Euclidean circular arc `orbitalArc`. -/
theorem mem_orbitalArc_iff_polar {center : Plane} {r φ θ : ℝ} {dir : Direction}
    (hr : 0 < r) (h1 : θ < twoPi) {r' γ : ℝ} (hr' : 0 < r') :
    polarPoint center r' γ ∈ orbitalArc center r φ dir θ ↔
      r' = r ∧ onArc dir φ θ γ := by
  unfold orbitalArc
  rw [Set.mem_ofPred_eq, onArc_iff_exists h1]
  constructor
  · rintro ⟨t, ht, hpt⟩
    obtain ⟨hreq, hθeq⟩ := (polarPoint_eq_iff hr' hr).mp hpt
    exact ⟨hreq, t, ht, hθeq⟩
  · rintro ⟨rfl, t, ht, hθeq⟩
    exact ⟨t, ht, (polarPoint_eq_iff hr hr).mpr ⟨rfl, hθeq⟩⟩

/-! ### Disk, features, orbital-radial leaders, and Euclidean crossing-freeness -/

/-- A circular disk `D` in the Euclidean plane with positive circumference `circumference`. -/
@[ext]
structure Disk where
  /-- Center point `d` of the disk in `ℝ²`. -/
  center : Plane
  /-- Circumference `C > 0` of the disk (equal to `∑ λ(p)` in an orbital labeling instance). -/
  circumference : ℝ
  /-- Positivity of the circumference. -/
  circumference_pos : 0 < circumference

/-- Radius `R = C / (2π)` of the disk `D`. -/
noncomputable def Disk.radius (D : Disk) : ℝ := D.circumference / twoPi

/-- Radius formula `D.radius = D.circumference / twoPi`. -/
theorem Disk.radius_eq (D : Disk) : D.radius = D.circumference / twoPi := by
  unfold Disk.radius; rfl

/-- Radius of a disk is strictly positive. -/
theorem Disk.radius_pos (D : Disk) : 0 < D.radius :=
  div_pos D.circumference_pos twoPi_pos

/-- `2π * R = C`. -/
theorem Disk.twoPi_mul_radius (D : Disk) : twoPi * D.radius = D.circumference :=
  mul_div_cancel₀ D.circumference twoPi_ne_zero

/-- The circular boundary `B = ∂D` of the disk `D`. -/
noncomputable def Disk.boundary (D : Disk) : Set Plane := Metric.sphere D.center D.radius

/-- Every polar point at radius `D.radius` lies on `D.boundary`. -/
theorem Disk.polarPoint_mem_boundary (D : Disk) (θ : ℝ) :
    polarPoint D.center D.radius θ ∈ D.boundary := by
  rw [Disk.boundary, Metric.mem_sphere, dist_polarPoint_center D.center D.radius_pos.le]

/-- A feature point `p` strictly inside the punctured disk `D \ {d}` given by its polar coordinates
`(radius, angle)` relative to `D.center` (representing `polarPoint D.center radius angle ∈ ℝ²`)
and its positive label length `labelLen`. -/
@[ext]
structure Feature (D : Disk) where
  /-- Radial distance `r_p ∈ (0, R]` from `D.center`. -/
  radius : ℝ
  /-- Polar angle `φ_p ∈ ℝ` around `D.center`. -/
  angle : ℝ
  /-- Label arc length `λ(p) > 0` along the boundary `B`. -/
  labelLen : ℝ
  /-- Feature is away from the center `d`. -/
  radius_pos : 0 < radius
  /-- Feature lies inside the disk `D`. -/
  radius_le : radius ≤ D.radius
  /-- Positive label length. -/
  labelLen_pos : 0 < labelLen

/-- Euclidean position of a feature `p` in `Plane = EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def Feature.point {D : Disk} (p : Feature D) : Plane :=
  polarPoint D.center p.radius p.angle

/-- Formula for `Feature.point p`. -/
theorem Feature.point_eq {D : Disk} (p : Feature D) :
    p.point = polarPoint D.center p.radius p.angle := by
  unfold Feature.point; rfl

/-- Euclidean distance from a feature to the disk center equals its radius. -/
theorem Feature.dist_center {D : Disk} (p : Feature D) :
    dist p.point D.center = p.radius :=
  dist_polarPoint_center D.center p.radius_pos.le p.angle

/-- Every feature point lies in the closed disk `Metric.closedBall D.center D.radius`. -/
theorem Feature.mem_closedBall {D : Disk} (p : Feature D) :
    p.point ∈ Metric.closedBall D.center D.radius := by
  rw [Metric.mem_closedBall, p.dist_center]
  exact p.radius_le

/-- An orbital-radial leader connecting feature `p` to a boundary port at angle `portAngle`
via an orbital circular arc in direction `dir` (spanning `directedAngle dir p.angle portAngle`)
followed by a radial line segment to `B`. -/
@[ext]
structure Leader {D : Disk} (p : Feature D) where
  /-- Angular coordinate `ψ` of the port `ξ(p) ∈ B`. -/
  portAngle : ℝ
  /-- Direction (`ccw` or `cw`) of the orbital arc from `p.angle` to `portAngle`. -/
  dir : Direction

/-- Angular span `θ ∈ [0, 2π)` of the orbital segment of leader `γ`. -/
noncomputable def Leader.orbitalAngle {D : Disk} {p : Feature D} (γ : Leader p) : ℝ :=
  directedAngle γ.dir p.angle γ.portAngle

/-- Equation for `Leader.orbitalAngle`. -/
theorem Leader.orbitalAngle_eq {D : Disk} {p : Feature D} (γ : Leader p) :
    γ.orbitalAngle = directedAngle γ.dir p.angle γ.portAngle := by
  unfold Leader.orbitalAngle; rfl

/-- The bend point `q = (r_p, ψ)` where the orbital arc meets the radial segment. -/
noncomputable def Leader.bendPoint {D : Disk} {p : Feature D} (γ : Leader p) : Plane :=
  polarPoint D.center p.radius γ.portAngle

/-- Equation for `Leader.bendPoint`. -/
theorem Leader.bendPoint_eq {D : Disk} {p : Feature D} (γ : Leader p) :
    γ.bendPoint = polarPoint D.center p.radius γ.portAngle := by
  unfold Leader.bendPoint; rfl

/-- The port point `ξ = (R, ψ) ∈ B` where the radial segment meets the boundary `B`. -/
noncomputable def Leader.portPoint {D : Disk} {p : Feature D} (γ : Leader p) : Plane :=
  polarPoint D.center D.radius γ.portAngle

/-- Equation for `Leader.portPoint`. -/
theorem Leader.portPoint_eq {D : Disk} {p : Feature D} (γ : Leader p) :
    γ.portPoint = polarPoint D.center D.radius γ.portAngle := by
  unfold Leader.portPoint; rfl

/-- The genuine Euclidean curve trace of an orbital-radial leader in `Plane`:
the union of its orbital circular arc and its radial straight-line segment `segment ℝ q ξ`. -/
noncomputable def Leader.trace {D : Disk} {p : Feature D} (γ : Leader p) : Set Plane :=
  orbitalArc D.center p.radius p.angle γ.dir γ.orbitalAngle ∪
    segment ℝ γ.bendPoint γ.portPoint

/-- Equation for `Leader.trace`. -/
theorem Leader.trace_eq {D : Disk} {p : Feature D} (γ : Leader p) :
    γ.trace = orbitalArc D.center p.radius p.angle γ.dir γ.orbitalAngle ∪
      segment ℝ γ.bendPoint γ.portPoint := by
  unfold Leader.trace; rfl

/-- Two leaders of the same feature with the same port angle (mod `2π`) and zero orbital angle
have identical Euclidean traces (the straight radial segment). -/
theorem Leader.trace_eq_of_orbitalAngle_zero {D : Disk} {p : Feature D}
    {γ₁ γ₂ : Leader p} (hport : wrapAngle γ₁.portAngle = wrapAngle γ₂.portAngle)
    (h1 : γ₁.orbitalAngle = 0) (h2 : γ₂.orbitalAngle = 0) :
    γ₁.trace = γ₂.trace := by
  unfold Leader.trace Leader.bendPoint Leader.portPoint orbitalArc
  rw [h1, h2]
  have hbp : polarPoint D.center p.radius γ₁.portAngle =
      polarPoint D.center p.radius γ₂.portAngle :=
    (polarPoint_eq_iff p.radius_pos p.radius_pos).mpr ⟨rfl, hport⟩
  have hpp : polarPoint D.center D.radius γ₁.portAngle =
      polarPoint D.center D.radius γ₂.portAngle :=
    (polarPoint_eq_iff D.radius_pos D.radius_pos).mpr ⟨rfl, hport⟩
  rw [hbp, hpp]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor <;> (
    rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have ht : t = 0 := le_antisymm ht1 ht0
    subst ht
    refine ⟨0, ⟨le_rfl, le_rfl⟩, ?_⟩
    cases γ₁.dir <;> cases γ₂.dir <;> simp)

/-- Leader length function `g(p, θ) = C / (2π) - r_p + r_p * θ` (Section 4, line 108). -/
noncomputable def leaderLengthFn {D : Disk} (p : Feature D) (θ : ℝ) : ℝ :=
  D.radius - p.radius + p.radius * θ

/-- Formula for `leaderLengthFn`. -/
theorem leaderLengthFn_eq {D : Disk} (p : Feature D) (θ : ℝ) :
    leaderLengthFn p θ = D.radius - p.radius + p.radius * θ := by
  unfold leaderLengthFn; rfl

/-- Length `l(p) = (R - r_p) + r_p * θ` of an orbital-radial leader `γ`. -/
noncomputable def Leader.length {D : Disk} {p : Feature D} (γ : Leader p) : ℝ :=
  leaderLengthFn p γ.orbitalAngle

/-- Formula for `Leader.length`. -/
theorem Leader.length_eq {D : Disk} {p : Feature D} (γ : Leader p) :
    γ.length = leaderLengthFn p γ.orbitalAngle := by
  unfold Leader.length; rfl

/-- Orbital angle of any leader is nonnegative. -/
theorem Leader.orbitalAngle_nonneg {D : Disk} {p : Feature D} (γ : Leader p) :
    0 ≤ γ.orbitalAngle := directedAngle_nonneg _ _ _

/-- Orbital angle of any leader is strictly less than `2π`. -/
theorem Leader.orbitalAngle_lt_twoPi {D : Disk} {p : Feature D} (γ : Leader p) :
    γ.orbitalAngle < twoPi := directedAngle_lt_twoPi _ _ _

/-- Length of any leader is nonnegative. -/
theorem Leader.length_nonneg {D : Disk} {p : Feature D} (γ : Leader p) :
    0 ≤ γ.length := by
  unfold Leader.length leaderLengthFn
  have h1 : 0 ≤ D.radius - p.radius := sub_nonneg.mpr p.radius_le
  have h2 : 0 ≤ p.radius * γ.orbitalAngle := mul_nonneg p.radius_pos.le γ.orbitalAngle_nonneg
  linarith

/-- Feature point `p.point` lies on the leader trace. -/
theorem Leader.feature_mem_trace {D : Disk} {p : Feature D} (γ : Leader p) :
    p.point ∈ γ.trace := by
  left
  refine ⟨0, ⟨le_rfl, γ.orbitalAngle_nonneg⟩, ?_⟩
  cases γ.dir <;> simp [Feature.point]

/-- Boundary port point `γ.portPoint` lies on the leader trace. -/
theorem Leader.port_mem_trace {D : Disk} {p : Feature D} (γ : Leader p) :
    γ.portPoint ∈ γ.trace :=
  Or.inr (right_mem_segment ℝ _ _)

/-- Bend point `γ.bendPoint` lies on the leader trace. -/
theorem Leader.bend_mem_trace {D : Disk} {p : Feature D} (γ : Leader p) :
    γ.bendPoint ∈ γ.trace :=
  Or.inr (left_mem_segment ℝ _ _)

/-- Polar-coordinate membership characterization for a leader trace. -/
theorem Leader.mem_trace_iff_polar {D : Disk} {p : Feature D} (γ : Leader p)
    {r θ : ℝ} (hr : 0 < r) :
    polarPoint D.center r θ ∈ γ.trace ↔
      (r = p.radius ∧ onArc γ.dir p.angle γ.orbitalAngle θ) ∨
      (r ∈ Set.Icc p.radius D.radius ∧ wrapAngle θ = wrapAngle γ.portAngle) := by
  unfold Leader.trace
  rw [Set.mem_union,
    mem_orbitalArc_iff_polar p.radius_pos γ.orbitalAngle_lt_twoPi hr,
    Leader.bendPoint, Leader.portPoint, mem_segment_polarPoint_iff p.radius_pos p.radius_le]
  constructor
  · rintro (h | ⟨r', hr', hpt⟩)
    · exact Or.inl h
    · have hr'_pos : 0 < r' := lt_of_lt_of_le p.radius_pos hr'.1
      obtain ⟨rfl, hθ⟩ := (polarPoint_eq_iff hr hr'_pos).mp hpt
      exact Or.inr ⟨hr', hθ⟩
  · rintro (h | ⟨hr', hθ⟩)
    · exact Or.inl h
    · right
      exact ⟨r, hr', (polarPoint_eq_iff hr hr).mpr ⟨rfl, hθ⟩⟩

/-- Every point on a leader trace has a positive-radius polar representation. -/
theorem Leader.exists_polar_of_mem_trace {D : Disk} {p : Feature D} {γ : Leader p}
    {x : Plane} (hx : x ∈ γ.trace) :
    ∃ r θ, 0 < r ∧ x = polarPoint D.center r θ := by
  rcases hx with ⟨t, _, rfl⟩ | hx
  · exact ⟨p.radius, _, p.radius_pos, rfl⟩
  · rw [Leader.bendPoint, Leader.portPoint,
      mem_segment_polarPoint_iff p.radius_pos p.radius_le] at hx
    rcases hx with ⟨r, hr, rfl⟩
    exact ⟨r, γ.portAngle, lt_of_lt_of_le p.radius_pos hr.1, rfl⟩

/-- Congruence of `onArc` with respect to `wrapAngle` on the tested angle. -/
theorem onArc_of_wrapAngle_eq {dir : Direction} {a θ γ₁ γ₂ : ℝ}
    (h : wrapAngle γ₁ = wrapAngle γ₂) (hon : onArc dir a θ γ₁) :
    onArc dir a θ γ₂ := by
  unfold onArc at hon ⊢
  cases dir
  · unfold directedAngle ccwDist at hon ⊢
    rwa [← wrapAngle_sub_wrapAngle_left, ← h, wrapAngle_sub_wrapAngle_left]
  · unfold directedAngle cwDist at hon ⊢
    rwa [← wrapAngle_sub_wrapAngle_right, ← h, wrapAngle_sub_wrapAngle_right]

/-- **Exact Euclidean-to-polar non-crossing characterization** for two orbital-radial leaders on
distinct radii `p₁.radius ≠ p₂.radius`: their Euclidean traces in `ℝ²` are disjoint if and only if
their ports are distinct and the inner leader's port angle does not lie on the outer leader's
orbital arc. -/
theorem disjoint_leaderTrace_iff_of_ne_radius {D : Disk} {p₁ p₂ : Feature D}
    (hne : p₁.radius ≠ p₂.radius) (γ₁ : Leader p₁) (γ₂ : Leader p₂) :
    Disjoint γ₁.trace γ₂.trace ↔
      wrapAngle γ₁.portAngle ≠ wrapAngle γ₂.portAngle ∧
      (p₂.radius < p₁.radius → ¬ onArc γ₁.dir p₁.angle γ₁.orbitalAngle γ₂.portAngle) ∧
      (p₁.radius < p₂.radius → ¬ onArc γ₂.dir p₂.angle γ₂.orbitalAngle γ₁.portAngle) := by
  rw [Set.disjoint_left]
  constructor
  · intro hdisj
    refine ⟨?_, ?_, ?_⟩
    · intro hport
      have h1 : γ₁.portPoint ∈ γ₁.trace := γ₁.port_mem_trace
      have h2 : γ₁.portPoint ∈ γ₂.trace := by
        rw [Leader.portPoint, γ₂.mem_trace_iff_polar D.radius_pos]
        exact Or.inr ⟨⟨p₂.radius_le, le_rfl⟩, hport⟩
      exact hdisj h1 h2
    · intro hlt hon
      have h1 : polarPoint D.center p₁.radius γ₂.portAngle ∈ γ₁.trace := by
        rw [γ₁.mem_trace_iff_polar p₁.radius_pos]
        exact Or.inl ⟨rfl, hon⟩
      have h2 : polarPoint D.center p₁.radius γ₂.portAngle ∈ γ₂.trace := by
        rw [γ₂.mem_trace_iff_polar p₁.radius_pos]
        exact Or.inr ⟨⟨hlt.le, p₁.radius_le⟩, rfl⟩
      exact hdisj h1 h2
    · intro hlt hon
      have h1 : polarPoint D.center p₂.radius γ₁.portAngle ∈ γ₁.trace := by
        rw [γ₁.mem_trace_iff_polar p₂.radius_pos]
        exact Or.inr ⟨⟨hlt.le, p₂.radius_le⟩, rfl⟩
      have h2 : polarPoint D.center p₂.radius γ₁.portAngle ∈ γ₂.trace := by
        rw [γ₂.mem_trace_iff_polar p₂.radius_pos]
        exact Or.inl ⟨rfl, hon⟩
      exact hdisj h1 h2
  · rintro ⟨hport, h21, h12⟩ x hx1 hx2
    obtain ⟨r, θ, hr, rfl⟩ := Leader.exists_polar_of_mem_trace hx1
    rw [γ₁.mem_trace_iff_polar hr] at hx1
    rw [γ₂.mem_trace_iff_polar hr] at hx2
    rcases hx1 with ⟨rfl, hon1⟩ | ⟨hr1, hθ1⟩
    · rcases hx2 with ⟨heq, _⟩ | ⟨hr2, hθ2⟩
      · exact hne heq
      · have hlt : p₂.radius < p₁.radius := lt_of_le_of_ne hr2.1 hne.symm
        exact h21 hlt (onArc_of_wrapAngle_eq hθ2 hon1)
    · rcases hx2 with ⟨rfl, hon2⟩ | ⟨_, hθ2⟩
      · have hlt : p₁.radius < p₂.radius := lt_of_le_of_ne hr1.1 hne
        exact h12 hlt (onArc_of_wrapAngle_eq hθ1 hon2)
      · exact hport (hθ1.symm.trans hθ2)

/-- General Euclidean-to-polar non-crossing criterion (without distinct-radii assumption):
includes equal-radius orbital-arc overlap. -/
theorem disjoint_leaderTrace_of_polar {D : Disk} {p₁ p₂ : Feature D}
    (γ₁ : Leader p₁) (γ₂ : Leader p₂)
    (hport : wrapAngle γ₁.portAngle ≠ wrapAngle γ₂.portAngle)
    (horb : p₁.radius = p₂.radius →
      ∀ θ, ¬ (onArc γ₁.dir p₁.angle γ₁.orbitalAngle θ ∧
        onArc γ₂.dir p₂.angle γ₂.orbitalAngle θ))
    (h21 : p₂.radius ≤ p₁.radius → ¬ onArc γ₁.dir p₁.angle γ₁.orbitalAngle γ₂.portAngle)
    (h12 : p₁.radius ≤ p₂.radius → ¬ onArc γ₂.dir p₂.angle γ₂.orbitalAngle γ₁.portAngle) :
    Disjoint γ₁.trace γ₂.trace := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  obtain ⟨r, θ, hr, rfl⟩ := Leader.exists_polar_of_mem_trace hx1
  rw [γ₁.mem_trace_iff_polar hr] at hx1
  rw [γ₂.mem_trace_iff_polar hr] at hx2
  rcases hx1 with ⟨rfl, hon1⟩ | ⟨hr1, hθ1⟩
  · rcases hx2 with ⟨heq, hon2⟩ | ⟨hr2, hθ2⟩
    · exact horb heq θ ⟨hon1, hon2⟩
    · exact h21 hr2.1 (onArc_of_wrapAngle_eq hθ2 hon1)
  · rcases hx2 with ⟨rfl, hon2⟩ | ⟨_, hθ2⟩
    · exact h12 hr1.1 (onArc_of_wrapAngle_eq hθ1 hon2)
    · exact hport (hθ1.symm.trans hθ2)

/-! ### The COSA Problem Space (Section 2) -/

/-- `[C]` Candidate port positions on the boundary `B`: locked to a finite candidate angle set
or free anywhere on `B`. -/
inductive CandidateMode where
  /-- Port candidates locked (`C^locked`) to angles in `candidates`. -/
  | locked (candidates : Finset ℝ)
  /-- Port candidates free (`C^free`) anywhere on `B`. -/
  | free

/-- `[O]` Cyclic order of labels around `B`: locked to a prescribed permutation or free. -/
inductive OrderMode (n : ℕ) where
  /-- Cyclic label order locked (`O^locked`) to permutation `order` (`k ↦ feature order k`). -/
  | locked (order : Equiv.Perm (Fin n))
  /-- Cyclic label order free (`O^free`). -/
  | free

/-- `[S]` Label size mode: uniform (`∀ p, λ(p) = 1`) or non-uniform. -/
inductive SizeMode where
  /-- Uniform label sizes (`S_≡`): every feature has `λ(p) = 1`. -/
  | uniform
  /-- Non-uniform label sizes (`S_≢`): arbitrary positive `λ(p)`. -/
  | nonUniform
  deriving DecidableEq, Repr

/-- `[A]` Port anchor ratio mode on labels (`ρ_L(p) ∈ [0, 1]`). -/
inductive AnchorMode (n : ℕ) where
  /-- Uniform and locked (`A_≡^locked`) to a single ratio `k ∈ [0, 1]`. -/
  | uniformLocked (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
  /-- Uniform and free (`A_≡^free`): any common ratio `k ∈ [0, 1]` may be chosen. -/
  | uniformFree
  /-- Non-uniform and locked (`A_≢^locked`) to prescribed ratios `ratios i ∈ [0, 1]`. -/
  | nonUniformLocked (ratios : Fin n → ℝ) (h0 : ∀ i, 0 ≤ ratios i) (h1 : ∀ i, ratios i ≤ 1)
  /-- Non-uniform and free (`A_≢^free`): ratios may be chosen freely and independently. -/
  | nonUniformFree

/-- An instance of the Orbital Boundary Labeling problem (Sections 1–2): a disk `D`, `n` features
whose label lengths sum to `D.circumference`, and the COSA variant specification. -/
structure OrbitalInstance (n : ℕ) where
  /-- The circular disk `D`. -/
  disk : Disk
  /-- The `n` feature points `p_1, ..., p_n`. -/
  features : Fin n → Feature disk
  /-- Normalization: label lengths sum to the circumference of `D`. -/
  sum_labelLen : ∑ i : Fin n, (features i).labelLen = disk.circumference
  /-- Candidate port constraint `[C]`. -/
  candMode : CandidateMode
  /-- Cyclic label order constraint `[O]`. -/
  orderMode : OrderMode n
  /-- Label size constraint `[S]`. -/
  sizeMode : SizeMode
  /-- Compatibility of `features` with `sizeMode`. -/
  size_compat : sizeMode = .uniform → ∀ i, (features i).labelLen = 1
  /-- Port anchor ratio constraint `[A]`. -/
  anchorMode : AnchorMode n

/-- Angular span `(2π / C) * λ(p)` of a feature's label along the circular boundary `B`. -/
noncomputable def OrbitalInstance.labelAngleSpan {n : ℕ} (inst : OrbitalInstance n) (i : Fin n) :
    ℝ :=
  twoPi * (inst.features i).labelLen / inst.disk.circumference

/-- Equation for `OrbitalInstance.labelAngleSpan`. -/
theorem OrbitalInstance.labelAngleSpan_eq {n : ℕ} (inst : OrbitalInstance n) (i : Fin n) :
    inst.labelAngleSpan i = twoPi * (inst.features i).labelLen / inst.disk.circumference := by
  unfold labelAngleSpan; rfl

/-- Every label angular span is strictly positive. -/
theorem OrbitalInstance.labelAngleSpan_pos {n : ℕ} (inst : OrbitalInstance n) (i : Fin n) :
    0 < inst.labelAngleSpan i := by
  unfold labelAngleSpan
  exact div_pos (mul_pos twoPi_pos (inst.features i).labelLen_pos) inst.disk.circumference_pos

/-- Label angular spans sum to `2π`. -/
theorem OrbitalInstance.sum_labelAngleSpan {n : ℕ} (inst : OrbitalInstance n) :
    ∑ i : Fin n, inst.labelAngleSpan i = twoPi := by
  unfold labelAngleSpan
  rw [← Finset.sum_div, ← Finset.mul_sum, inst.sum_labelLen,
    mul_div_cancel_right₀ _ inst.disk.circumference_pos.ne']

/-- Cumulative angular offset of the `k`-th label under cyclic order `order` (going CCW from
`baseAngle`). -/
noncomputable def OrbitalInstance.prefixAngle {n : ℕ} (inst : OrbitalInstance n)
    (order : Equiv.Perm (Fin n)) (k : Fin n) : ℝ :=
  ∑ j : Fin n with j.val < k.val, inst.labelAngleSpan (order j)

/-- Equation for `OrbitalInstance.prefixAngle`. -/
theorem OrbitalInstance.prefixAngle_eq {n : ℕ} (inst : OrbitalInstance n)
    (order : Equiv.Perm (Fin n)) (k : Fin n) :
    inst.prefixAngle order k = ∑ j : Fin n with j.val < k.val, inst.labelAngleSpan (order j) := by
  unfold prefixAngle; rfl

/-- Cumulative prefix angles are nonnegative. -/
theorem OrbitalInstance.prefixAngle_nonneg {n : ℕ} (inst : OrbitalInstance n)
    (order : Equiv.Perm (Fin n)) (k : Fin n) :
    0 ≤ inst.prefixAngle order k :=
  Finset.sum_nonneg fun j _ => (inst.labelAngleSpan_pos (order j)).le

/-- Prefix angle plus label span is at most `2π`. -/
theorem OrbitalInstance.prefixAngle_add_span_le_twoPi {n : ℕ} (inst : OrbitalInstance n)
    (order : Equiv.Perm (Fin n)) (k : Fin n) :
    inst.prefixAngle order k + inst.labelAngleSpan (order k) ≤ twoPi := by
  unfold prefixAngle
  have hnotmem : k ∉ (Finset.univ.filter fun j : Fin n => j.val < k.val) := by simp
  rw [add_comm, ← Finset.sum_insert (f := fun j : Fin n => inst.labelAngleSpan (order j)) hnotmem]
  calc
    ∑ j ∈ insert k (Finset.univ.filter fun j : Fin n => j.val < k.val),
        inst.labelAngleSpan (order j)
      ≤ ∑ j : Fin n, inst.labelAngleSpan (order j) :=
        Finset.sum_le_univ_sum_of_nonneg fun j => (inst.labelAngleSpan_pos _).le
    _ = ∑ i : Fin n, inst.labelAngleSpan i := Equiv.sum_comp order inst.labelAngleSpan
    _ = twoPi := inst.sum_labelAngleSpan

/-- Prefix angles are strictly less than `2π`. -/
theorem OrbitalInstance.prefixAngle_lt_twoPi {n : ℕ} (inst : OrbitalInstance n)
    (order : Equiv.Perm (Fin n)) (k : Fin n) :
    inst.prefixAngle order k < twoPi := by
  have h1 := inst.prefixAngle_add_span_le_twoPi order k
  have h2 := inst.labelAngleSpan_pos (order k)
  linarith

/-- Two permutations define the same cyclic order on `Fin n` iff one is a cyclic shift of the
other. -/
def SameCyclicOrder {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∃ shift : ℕ, ∀ k : Fin n, τ k = σ ⟨(k.val + shift) % n, Nat.mod_lt _ (Fin.pos k)⟩

/-- Characterization of `SameCyclicOrder`. -/
theorem sameCyclicOrder_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    SameCyclicOrder σ τ ↔
      ∃ shift : ℕ, ∀ k : Fin n, τ k = σ ⟨(k.val + shift) % n, Nat.mod_lt _ (Fin.pos k)⟩ := by
  unfold SameCyclicOrder; rfl

/-- Every permutation has the same cyclic order as itself. -/
theorem SameCyclicOrder.refl {n : ℕ} (σ : Equiv.Perm (Fin n)) : SameCyclicOrder σ σ :=
  ⟨0, fun k => by simp [Nat.mod_eq_of_lt k.isLt]⟩

/-- A (possibly crossing) orbital boundary labeling `L` of `inst`:
an ordered non-overlapping tiling of the boundary `B` starting at `baseAngle` in cyclic order
`order`, port ratios `ratios i ∈ [0, 1]`, and leader directions `dirs i`.
The port angle of feature `order k` is `baseAngle + prefixAngle order k + ratios (order k) *
labelAngleSpan (order k)`. -/
@[ext]
structure RawLabeling {n : ℕ} (inst : OrbitalInstance n) where
  /-- Starting angle `s_L(order 0)` of the first label along `B`. -/
  baseAngle : ℝ
  /-- Cyclic ordering `order` of labels around `B` (position `k ↦ feature order k`). -/
  order : Equiv.Perm (Fin n)
  /-- Port ratio `ρ_L(i) ∈ [0, 1]` on each feature's label arc. -/
  ratios : Fin n → ℝ
  /-- Lower bound `0 ≤ ρ_L(i)`. -/
  ratios_nonneg : ∀ i, 0 ≤ ratios i
  /-- Upper bound `ρ_L(i) ≤ 1`. -/
  ratios_le_one : ∀ i, ratios i ≤ 1
  /-- Orbital arc direction (`ccw` or `cw`) of each feature's leader. -/
  dirs : Fin n → Direction

/-- Starting angle `s_L(i)` of feature `i`'s label arc on `B`. -/
noncomputable def RawLabeling.labelStartAngle {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) : ℝ :=
  L.baseAngle + inst.prefixAngle L.order (L.order.symm i)

/-- Formula for `RawLabeling.labelStartAngle`. -/
theorem RawLabeling.labelStartAngle_eq {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) :
    L.labelStartAngle i = L.baseAngle + inst.prefixAngle L.order (L.order.symm i) := by
  unfold labelStartAngle; rfl

/-- Ending angle `e_L(i)` of feature `i`'s label arc on `B`. -/
noncomputable def RawLabeling.labelEndAngle {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) : ℝ :=
  L.labelStartAngle i + inst.labelAngleSpan i

/-- Formula for `RawLabeling.labelEndAngle`. -/
theorem RawLabeling.labelEndAngle_eq {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) :
    L.labelEndAngle i = L.labelStartAngle i + inst.labelAngleSpan i := by
  unfold labelEndAngle; rfl

/-- Port angle `ξ_L(i)` of feature `i` on `B`. -/
noncomputable def RawLabeling.portAngle {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) : ℝ :=
  L.labelStartAngle i + L.ratios i * inst.labelAngleSpan i

/-- Formula for `RawLabeling.portAngle`. -/
theorem RawLabeling.portAngle_eq {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) :
    L.portAngle i = L.labelStartAngle i + L.ratios i * inst.labelAngleSpan i := by
  unfold portAngle; rfl

/-- The orbital-radial leader assigned to feature `i` by `L`. -/
noncomputable def RawLabeling.leader {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) : Leader (inst.features i) :=
  ⟨L.portAngle i, L.dirs i⟩

/-- Formula for `RawLabeling.leader`. -/
theorem RawLabeling.leader_eq {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) :
    L.leader i = ⟨L.portAngle i, L.dirs i⟩ := by
  unfold leader; rfl

/-- Port angle projection of `L.leader i`. -/
@[simp]
theorem RawLabeling.leader_portAngle {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) :
    (L.leader i).portAngle = L.portAngle i := by
  unfold leader; rfl

/-- Direction projection of `L.leader i`. -/
@[simp]
theorem RawLabeling.leader_dir {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) (i : Fin n) :
    (L.leader i).dir = L.dirs i := by
  unfold leader; rfl

/-- Total leader length `h(L) = ∑_{i} l(p_i)` of a labeling `L`. -/
noncomputable def RawLabeling.totalLength {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) : ℝ :=
  ∑ i : Fin n, (L.leader i).length

/-- Formula for `RawLabeling.totalLength`. -/
theorem RawLabeling.totalLength_eq {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) :
    L.totalLength = ∑ i : Fin n, (L.leader i).length := by
  unfold totalLength; rfl

/-- Pairwise Euclidean crossing-freeness of all leaders in `L`. -/
def RawLabeling.IsCrossingFree {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) : Prop :=
  ∀ i j : Fin n, i ≠ j → Disjoint (L.leader i).trace (L.leader j).trace

/-- Characterization of `RawLabeling.IsCrossingFree`. -/
theorem RawLabeling.isCrossingFree_iff {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) :
    L.IsCrossingFree ↔ ∀ i j : Fin n, i ≠ j → Disjoint (L.leader i).trace (L.leader j).trace := by
  unfold IsCrossingFree; rfl

/-- A raw labeling `L` satisfies all COSA constraints `[C], [O], [A]` of `inst`
(allowing leader crossings; used in Lemma 3.2 and bipartite matching reductions). -/
def RawLabeling.SatisfiesCOSA {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) : Prop :=
  (match inst.candMode with
    | .free => True
    | .locked C => ∀ i : Fin n, ∃ c ∈ C, wrapAngle (L.portAngle i) = wrapAngle c) ∧
  (match inst.orderMode with
    | .free => True
    | .locked ord => SameCyclicOrder ord L.order) ∧
  (match inst.anchorMode with
    | .uniformLocked k _ _ => ∀ i, L.ratios i = k
    | .uniformFree => ∃ k, 0 ≤ k ∧ k ≤ 1 ∧ ∀ i, L.ratios i = k
    | .nonUniformLocked K _ _ => ∀ i, L.ratios i = K i
    | .nonUniformFree => True)

/-- Characterization of `RawLabeling.SatisfiesCOSA`. -/
theorem RawLabeling.satisfiesCOSA_iff {n : ℕ} {inst : OrbitalInstance n}
    (L : RawLabeling inst) :
    L.SatisfiesCOSA ↔
      (match inst.candMode with
        | .free => True
        | .locked C => ∀ i : Fin n, ∃ c ∈ C, wrapAngle (L.portAngle i) = wrapAngle c) ∧
      (match inst.orderMode with
        | .free => True
        | .locked ord => SameCyclicOrder ord L.order) ∧
      (match inst.anchorMode with
        | .uniformLocked k _ _ => ∀ i, L.ratios i = k
        | .uniformFree => ∃ k, 0 ≤ k ∧ k ≤ 1 ∧ ∀ i, L.ratios i = k
        | .nonUniformLocked K _ _ => ∀ i, L.ratios i = K i
        | .nonUniformFree => True) := by
  unfold SatisfiesCOSA; rfl

/-- A valid (feasible) orbital boundary labeling: satisfies all COSA constraints and is
Euclidean crossing-free. -/
def IsValidLabeling {n : ℕ} (inst : OrbitalInstance n) (L : RawLabeling inst) : Prop :=
  L.SatisfiesCOSA ∧ L.IsCrossingFree

/-- Characterization of `IsValidLabeling`. -/
theorem isValidLabeling_iff {n : ℕ} (inst : OrbitalInstance n) (L : RawLabeling inst) :
    IsValidLabeling inst L ↔ L.SatisfiesCOSA ∧ L.IsCrossingFree := by
  unfold IsValidLabeling; rfl

/-- A raw labeling `L` is leader-length minimal among all COSA-admissible (possibly crossing)
raw labelings. -/
def IsMinRawLabeling {n : ℕ} (inst : OrbitalInstance n) (L : RawLabeling inst) : Prop :=
  L.SatisfiesCOSA ∧ ∀ L' : RawLabeling inst, L'.SatisfiesCOSA → L.totalLength ≤ L'.totalLength

/-- Characterization of `IsMinRawLabeling`. -/
theorem isMinRawLabeling_iff {n : ℕ} (inst : OrbitalInstance n) (L : RawLabeling inst) :
    IsMinRawLabeling inst L ↔
      L.SatisfiesCOSA ∧ ∀ L' : RawLabeling inst, L'.SatisfiesCOSA →
        L.totalLength ≤ L'.totalLength := by
  unfold IsMinRawLabeling; rfl

/-- A valid labeling `L` is optimal if it minimizes total leader length over all valid
crossing-free labelings. -/
def IsOptimalLabeling {n : ℕ} (inst : OrbitalInstance n) (L : RawLabeling inst) : Prop :=
  IsValidLabeling inst L ∧ ∀ L' : RawLabeling inst, IsValidLabeling inst L' →
    L.totalLength ≤ L'.totalLength

/-- Characterization of `IsOptimalLabeling`. -/
theorem isOptimalLabeling_iff {n : ℕ} (inst : OrbitalInstance n) (L : RawLabeling inst) :
    IsOptimalLabeling inst L ↔
      IsValidLabeling inst L ∧ ∀ L' : RawLabeling inst, IsValidLabeling inst L' →
        L.totalLength ≤ L'.totalLength := by
  unfold IsOptimalLabeling; rfl

/-- Distinct-radii general position assumption: all features lie on concentric circles of pairwise
distinct radii. -/
def DistinctRadii {n : ℕ} (inst : OrbitalInstance n) : Prop :=
  Function.Injective fun i : Fin n => (inst.features i).radius

/-- Characterization of `DistinctRadii`. -/
theorem distinctRadii_iff {n : ℕ} (inst : OrbitalInstance n) :
    DistinctRadii inst ↔ Function.Injective fun i : Fin n => (inst.features i).radius := by
  unfold DistinctRadii; rfl

/-- Feature `i₀` is the unique strictly innermost feature of `inst`. -/
def IsInnermost {n : ℕ} (inst : OrbitalInstance n) (i₀ : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ i₀ → (inst.features i₀).radius < (inst.features j).radius

/-- Characterization of `IsInnermost`. -/
theorem isInnermost_iff {n : ℕ} (inst : OrbitalInstance n) (i₀ : Fin n) :
    IsInnermost inst i₀ ↔
      ∀ j : Fin n, j ≠ i₀ → (inst.features i₀).radius < (inst.features j).radius := by
  unfold IsInnermost; rfl

/-- Every nonempty distinct-radii instance has a unique strictly innermost feature. -/
theorem exists_isInnermost {n : ℕ} [NeZero n] {inst : OrbitalInstance n}
    (hdr : DistinctRadii inst) : ∃ i₀ : Fin n, IsInnermost inst i₀ := by
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin n => (inst.features i).radius) Finset.univ_nonempty
  refine ⟨i₀, fun j hj => ?_⟩
  exact lt_of_le_of_ne (hmin j (Finset.mem_univ j)) fun heq => hj (hdr heq.symm)

/-- For uniform label sizes and uniform port ratio, the port angle of the `k`-th label is
`baseAngle + (k + ρ) * (2π / n)`. -/
theorem RawLabeling.portAngle_uniform {n : ℕ} {inst : OrbitalInstance n}
    (hunif : inst.sizeMode = .uniform) (L : RawLabeling inst) {ρ : ℝ}
    (hρ : ∀ i, L.ratios i = ρ) (k : Fin n) :
    L.portAngle (L.order k) = L.baseAngle + ((k.val : ℝ) + ρ) * (twoPi / (n : ℝ)) := by
  have hlen : ∀ i, (inst.features i).labelLen = 1 := inst.size_compat hunif
  have hcirc : inst.disk.circumference = (n : ℝ) := by
    rw [← inst.sum_labelLen]
    simp [hlen]
  have hspan : ∀ i, inst.labelAngleSpan i = twoPi / (n : ℝ) := by
    intro i
    simp [OrbitalInstance.labelAngleSpan, hlen i, hcirc]
  have hpref : inst.prefixAngle L.order k = (k.val : ℝ) * (twoPi / (n : ℝ)) := by
    unfold OrbitalInstance.prefixAngle
    simp only [hspan, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter fun j : Fin n => j.val < k.val).card = k.val := by
      have heq : (Finset.univ.filter fun j : Fin n => j.val < k.val) =
          (Finset.range k.val).attach.map
            ⟨fun m => ⟨m.1, lt_trans (Finset.mem_range.mp m.2) k.isLt⟩,
              fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj
          exact ⟨j.val, hj, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩
          exact hm
      rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact_mod_cast hcard
  unfold RawLabeling.portAngle RawLabeling.labelStartAngle
  rw [Equiv.symm_apply_apply, hpref, hρ, hspan]
  ring

/-- Ports of a uniform-size, uniform-ratio labeling are pairwise distinct modulo `2π`. -/
theorem RawLabeling.portAngle_wrap_injective_uniform {n : ℕ} {inst : OrbitalInstance n}
    (hunif : inst.sizeMode = .uniform) (L : RawLabeling inst) {ρ : ℝ}
    (hρ : ∀ i, L.ratios i = ρ) :
    Function.Injective fun i : Fin n => wrapAngle (L.portAngle i) := by
  intro i j hij
  set ki := L.order.symm i
  set kj := L.order.symm j
  have hi : i = L.order ki := (L.order.apply_symm_apply i).symm
  have hj : j = L.order kj := (L.order.apply_symm_apply j).symm
  rw [hi, hj] at hij ⊢
  dsimp only at hij
  rw [L.portAngle_uniform hunif hρ ki, L.portAngle_uniform hunif hρ kj, wrapAngle_eq_iff] at hij
  rcases hij with ⟨m, hm⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos ki)
  have hdiff : ((ki.val : ℝ) - (kj.val : ℝ)) / (n : ℝ) = (m : ℝ) := by
    have h1 : (((ki.val : ℝ) - (kj.val : ℝ)) / (n : ℝ)) * twoPi = (m : ℝ) * twoPi := by
      rw [← hm]; ring
    exact mul_right_cancel₀ twoPi_ne_zero h1
  have hm0 : m = 0 := by
    have hlt1 : ((ki.val : ℝ) - (kj.val : ℝ)) / (n : ℝ) < 1 := by
      rw [div_lt_one hn]
      have : (ki.val : ℝ) < n := by exact_mod_cast ki.isLt
      have : (0 : ℝ) ≤ kj.val := Nat.cast_nonneg _
      linarith
    have hgt1 : (-1 : ℝ) < ((ki.val : ℝ) - (kj.val : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hn]
      have : (kj.val : ℝ) < n := by exact_mod_cast kj.isLt
      have : (0 : ℝ) ≤ ki.val := Nat.cast_nonneg _
      linarith
    rw [hdiff] at hlt1 hgt1
    have h1 : m < 1 := by exact_mod_cast hlt1
    have h2 : -1 < m := by exact_mod_cast hgt1
    omega
  subst hm0
  simp only [Int.cast_zero, div_eq_zero_iff, hn.ne', or_false] at hdiff
  have hval : ki.val = kj.val := by exact_mod_cast sub_eq_zero.mp hdiff
  rw [Fin.ext hval]

/-! ### Non-vacuity witness on a non-degenerate 3-feature Euclidean disk -/

/-- Non-degenerate 3-feature uniform disk instance with pairwise distinct radii `0.1, 0.2, 0.3`
inside a disk of circumference `3` (radius `3 / (2π) ≈ 0.477`). -/
noncomputable def sampleThreeFeatureInstance : OrbitalInstance 3 where
  disk := ⟨0, 3, by norm_num⟩
  features := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨1 / 10, 0, 1, by norm_num, by
        unfold Disk.radius twoPi; rw [le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨1, _⟩ => ⟨2 / 10, twoPi / 3, 1, by norm_num, by
        unfold Disk.radius twoPi; rw [le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
    | ⟨2, _⟩ => ⟨3 / 10, 2 * twoPi / 3, 1, by norm_num, by
        unfold Disk.radius twoPi; rw [le_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_four], by norm_num⟩
  sum_labelLen := by norm_num [Fin.sum_univ_three]
  candMode := .free
  orderMode := .free
  sizeMode := .uniform
  size_compat := fun _ i => by fin_cases i <;> rfl
  anchorMode := .uniformLocked 0 le_rfl zero_le_one

/-- Concrete non-degenerate witness: `sampleThreeFeatureInstance` has distinct radii and admits a
strictly crossing-free valid labeling with radial straight-line leaders. -/
theorem exists_nondegenerate_valid_labeling :
    DistinctRadii sampleThreeFeatureInstance ∧
    ∃ L : RawLabeling sampleThreeFeatureInstance,
      IsValidLabeling sampleThreeFeatureInstance L ∧
      L.totalLength = 3 * sampleThreeFeatureInstance.disk.radius - 6 / 10 := by
  have hdr : DistinctRadii sampleThreeFeatureInstance := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [sampleThreeFeatureInstance] at hij ⊢ <;>
      norm_num at hij
  let L₀ : RawLabeling sampleThreeFeatureInstance :=
    ⟨0, Equiv.refl _, fun _ => 0, fun _ => le_rfl, fun _ => zero_le_one, fun _ => .ccw⟩
  have hport_eq : ∀ k : Fin 3, L₀.portAngle k = (sampleThreeFeatureInstance.features k).angle := by
    intro k
    have h := L₀.portAngle_uniform rfl (ρ := 0) (fun _ => rfl) k
    fin_cases k <;> simp only [L₀, sampleThreeFeatureInstance, Equiv.refl_apply] at h ⊢ <;>
      linarith
  have horb_zero : ∀ k : Fin 3, (L₀.leader k).orbitalAngle = 0 := by
    intro k
    change directedAngle .ccw (sampleThreeFeatureInstance.features k).angle (L₀.portAngle k) = 0
    rw [hport_eq k]
    simp [directedAngle]
  refine ⟨hdr, L₀, ?_, ?_⟩
  · refine ⟨⟨trivial, trivial, fun _ => rfl⟩, ?_⟩
    intro i j hij
    have hne : (sampleThreeFeatureInstance.features i).radius ≠
        (sampleThreeFeatureInstance.features j).radius := fun h => hij (hdr h)
    rw [disjoint_leaderTrace_iff_of_ne_radius hne]
    have hpi : wrapAngle (L₀.leader i).portAngle ≠ wrapAngle (L₀.leader j).portAngle :=
      fun h => hij (L₀.portAngle_wrap_injective_uniform rfl (fun _ => rfl) h)
    refine ⟨hpi, fun _ hon => ?_, fun _ hon => ?_⟩
    · rw [horb_zero i] at hon
      change ccwDist (sampleThreeFeatureInstance.features i).angle (L₀.portAngle j) ≤ 0 at hon
      have h0 : ccwDist (sampleThreeFeatureInstance.features i).angle (L₀.portAngle j) = 0 :=
        le_antisymm hon (ccwDist_nonneg _ _)
      rw [ccwDist_eq_zero_iff, ← hport_eq i] at h0
      exact hpi h0
    · rw [horb_zero j] at hon
      change ccwDist (sampleThreeFeatureInstance.features j).angle (L₀.portAngle i) ≤ 0 at hon
      have h0 : ccwDist (sampleThreeFeatureInstance.features j).angle (L₀.portAngle i) = 0 :=
        le_antisymm hon (ccwDist_nonneg _ _)
      rw [ccwDist_eq_zero_iff, ← hport_eq j] at h0
      exact hpi h0.symm
  · have hlen : ∀ k : Fin 3, (L₀.leader k).length =
        sampleThreeFeatureInstance.disk.radius -
          (sampleThreeFeatureInstance.features k).radius := by
      intro k
      unfold Leader.length leaderLengthFn
      rw [horb_zero k, mul_zero, add_zero]
    unfold RawLabeling.totalLength
    rw [Fin.sum_univ_three, hlen 0, hlen 1, hlen 2]
    simp only [sampleThreeFeatureInstance]
    ring

end Papers.arxiv_2403_19052
