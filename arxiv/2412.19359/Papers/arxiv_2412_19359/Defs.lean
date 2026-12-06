module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian C. Kiedrowski, Emily H. Vu,
   "Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media",
   arXiv:2412.19359 (v1), https://arxiv.org/abs/2412.19359. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Definitions for Transit-Length Distributions in Binary Markovian Mixed Media

Core mathematical definitions and basic API for the formalization of Brian C. Kiedrowski and
Emily H. Vu, *Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media*,
`arXiv:2412.19359v1` (2024), Section 2.

## Main declarations

* `Papers.«arxiv-2412.19359».rateFromMeanChord`, `halfRateDiff`, `rateRatio`,
  `equilibriumVolumeFrac`: binary Markovian mixture parameters.
* `Papers.«arxiv-2412.19359».netDist`, `transitFromNet`: affine coordinate bijection between
  transit length `ℓ ∈ (0, s)` and net distance `x ∈ (-s, s)`.
* `Papers.«arxiv-2412.19359».mocFactorA`, `mocFactorB`, `tildeOddTerm`, `tildeEvenTerm`:
  method-of-characteristics integrating factors and Neumann expansion terms.
* `Papers.«arxiv-2412.19359».netDistDensityA`, `netDistDensityB`, `transitDensityAA`,
  `transitDensityAB`, `transitDensityA`: continuous parts of the exact net-distance and
  transit-length probability densities in terms of `Real.besselI`.
* `Papers.«arxiv-2412.19359».transitMeasureAA`, `transitMeasureAB`, `transitMeasureA`:
  full transit-length probability measures combining boundary Dirac masses and continuous
  densities.
* `Papers.«arxiv-2412.19359».uFromEll`, `ellFromU`, `asympSqrtDensityUAA`,
  `asympSqrtDensityUAB`, `asympBCoeff`, `asympUMinus`, `asympUPlus`, `asympNormConst`,
  `asympLinearDensityU`, `asympLinearDensityEll`: asymptotic coordinate change, skewed
  Gaussian approximations, truncation bounds, and normalization constants via `TauCeti.Real.erf`.

## Source correspondence

* `bck_transistLengthDistribution.tex` (`arXiv:2412.19359v1`),
  Sections 2.1–2.2 (Eqs. (1a)–(43)).
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped Nat

namespace Papers.arxiv_2412_19359

/-! ### Mixture parameters and coordinate transforms -/

/-- Exponential transition rate per unit distance from mean chord length `Λ`. -/
def rateFromMeanChord (Λ : ℝ) : ℝ :=
  1 / Λ

theorem rateFromMeanChord_def (Λ : ℝ) : rateFromMeanChord Λ = 1 / Λ := by
  unfold rateFromMeanChord; rfl

/-- Half-difference of transition rates `ν = (α - β) / 2`. -/
def halfRateDiff (α β : ℝ) : ℝ :=
  (α - β) / 2

theorem halfRateDiff_def (α β : ℝ) : halfRateDiff α β = (α - β) / 2 := by
  unfold halfRateDiff; rfl

/-- Ratio of transition rates `k = β / α`. -/
def rateRatio (α β : ℝ) : ℝ :=
  β / α

theorem rateRatio_def (α β : ℝ) : rateRatio α β = β / α := by
  unfold rateRatio; rfl

/-- Equilibrium volume fraction of material `A`, `ω = β / (α + β) = Λ_A / (Λ_A + Λ_B)`. -/
def equilibriumVolumeFrac (α β : ℝ) : ℝ :=
  β / (α + β)

theorem equilibriumVolumeFrac_def (α β : ℝ) : equilibriumVolumeFrac α β = β / (α + β) := by
  unfold equilibriumVolumeFrac; rfl

/-- Volume fraction identity in terms of mean chord lengths `Λ_A, Λ_B > 0`. -/
theorem equilibriumVolumeFrac_rateFromMeanChord {Λ_A Λ_B : ℝ} (hA : 0 < Λ_A) (hB : 0 < Λ_B) :
    equilibriumVolumeFrac (rateFromMeanChord Λ_A) (rateFromMeanChord Λ_B) =
      Λ_A / (Λ_A + Λ_B) := by
  rw [equilibriumVolumeFrac_def, rateFromMeanChord_def, rateFromMeanChord_def]
  field_simp
  ring

/-- Volume fraction identity in terms of the rate ratio `k = β / α`. -/
theorem equilibriumVolumeFrac_eq_ratio {α k : ℝ} (hα : α ≠ 0) :
    equilibriumVolumeFrac α (k * α) = k / (1 + k) := by
  rw [equilibriumVolumeFrac_def]
  field_simp

/-- Volume fraction lies in `(0, 1)` for positive rates `α, β > 0`. -/
theorem equilibriumVolumeFrac_mem_Ioo {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    equilibriumVolumeFrac α β ∈ Ioo 0 1 := by
  rw [equilibriumVolumeFrac_def]
  refine ⟨div_pos hβ (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Net distance `x = 2 * ℓ - s` from transit length `ℓ` and total chord distance `s`. -/
def netDist (ℓ s : ℝ) : ℝ :=
  2 * ℓ - s

theorem netDist_def (ℓ s : ℝ) : netDist ℓ s = 2 * ℓ - s := by
  unfold netDist; rfl

/-- Transit length `ℓ = (x + s) / 2` recovered from net distance `x` and total distance `s`. -/
def transitFromNet (x s : ℝ) : ℝ :=
  (x + s) / 2

theorem transitFromNet_def (x s : ℝ) : transitFromNet x s = (x + s) / 2 := by
  unfold transitFromNet; rfl

@[simp]
theorem transitFromNet_netDist (ℓ s : ℝ) : transitFromNet (netDist ℓ s) s = ℓ := by
  rw [transitFromNet_def, netDist_def]
  ring

@[simp]
theorem netDist_transitFromNet (x s : ℝ) : netDist (transitFromNet x s) s = x := by
  rw [netDist_def, transitFromNet_def]
  ring

/-- The open cone `|x| < s` corresponds to `ℓ ∈ (0, s)` under `ℓ = (x + s) / 2`. -/
theorem abs_lt_iff_transitFromNet_mem_Ioo {x s : ℝ} :
    |x| < s ↔ transitFromNet x s ∈ Ioo 0 s := by
  rw [transitFromNet_def, abs_lt, mem_Ioo]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Complementary open interval characterization `|netDist ℓ s| < s ↔ ℓ ∈ (0, s)`. -/
theorem abs_netDist_lt_iff {ℓ s : ℝ} : |netDist ℓ s| < s ↔ ℓ ∈ Ioo 0 s := by
  rw [abs_lt_iff_transitFromNet_mem_Ioo, transitFromNet_netDist]

/-! ### Method-of-characteristics integrating factors and Neumann expansion terms -/

/-- Integrating factor converting `p̃_A^m` to `p_A^m`. -/
def mocFactorA (α β x s : ℝ) : ℝ :=
  Real.exp (-α * s + halfRateDiff α β * (s - x))

theorem mocFactorA_def (α β x s : ℝ) :
    mocFactorA α β x s = Real.exp (-α * s + halfRateDiff α β * (s - x)) := by
  unfold mocFactorA; rfl

/-- Integrating factor converting `p̃_B^m` to `p_B^m`. -/
def mocFactorB (α β x s : ℝ) : ℝ :=
  Real.exp (-β * s - halfRateDiff α β * (s + x))

theorem mocFactorB_def (α β x s : ℝ) :
    mocFactorB α β x s = Real.exp (-β * s - halfRateDiff α β * (s + x)) := by
  unfold mocFactorB; rfl

/-- The two method-of-characteristics integrating factors are algebraically identical. -/
theorem mocFactorA_eq_mocFactorB (α β x s : ℝ) :
    mocFactorA α β x s = mocFactorB α β x s := by
  rw [mocFactorA_def, mocFactorB_def, halfRateDiff_def]
  congr 1
  ring

/-- Value of the integrating factor in transit-length coordinates `x = 2 * ℓ - s`. -/
@[simp]
theorem mocFactorA_netDist (α β ℓ s : ℝ) :
    mocFactorA α β (netDist ℓ s) s = Real.exp (-α * ℓ - β * (s - ℓ)) := by
  rw [mocFactorA_def, netDist_def, halfRateDiff_def]
  congr 1
  ring

/-- Transformed odd-transition term `p̃_{B|A}^{2n+1}(x, s)` when `(r₁, r₂) = (α, β)`. -/
def tildeOddTerm (r₁ r₂ : ℝ) (n : ℕ) (x s : ℝ) : ℝ :=
  if |x| < s then
    r₁ ^ (n + 1) * r₂ ^ n / (2 * 2 ^ (2 * n) * ((n ! : ℝ) ^ 2)) * (s + x) ^ n * (s - x) ^ n
  else 0

theorem tildeOddTerm_def (r₁ r₂ : ℝ) (n : ℕ) (x s : ℝ) :
    tildeOddTerm r₁ r₂ n x s =
      if |x| < s then
        r₁ ^ (n + 1) * r₂ ^ n / (2 * 2 ^ (2 * n) * ((n ! : ℝ) ^ 2)) *
          (s + x) ^ n * (s - x) ^ n
      else 0 := by
  unfold tildeOddTerm; rfl

/-- Transformed even-transition term `p̃_{A|A}^{2n+2}(x, s)` when `(r₁, r₂) = (α, β)`. -/
def tildeEvenTerm (r₁ r₂ : ℝ) (n : ℕ) (x s : ℝ) : ℝ :=
  if |x| < s then
    (r₁ * r₂) ^ (n + 1) / (2 * 2 ^ (2 * n + 1) * ((n ! : ℝ) * ((n + 1)! : ℝ))) *
      (s + x) ^ (n + 1) * (s - x) ^ n
  else 0

theorem tildeEvenTerm_def (r₁ r₂ : ℝ) (n : ℕ) (x s : ℝ) :
    tildeEvenTerm r₁ r₂ n x s =
      if |x| < s then
        (r₁ * r₂) ^ (n + 1) / (2 * 2 ^ (2 * n + 1) * ((n ! : ℝ) * ((n + 1)! : ℝ))) *
          (s + x) ^ (n + 1) * (s - x) ^ n
      else 0 := by
  unfold tildeEvenTerm; rfl

@[simp]
theorem tildeOddTerm_of_lt {r₁ r₂ : ℝ} (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    tildeOddTerm r₁ r₂ n x s =
      r₁ ^ (n + 1) * r₂ ^ n / (2 * 2 ^ (2 * n) * ((n ! : ℝ) ^ 2)) * (s + x) ^ n * (s - x) ^ n := by
  simp [tildeOddTerm_def, hxs]

@[simp]
theorem tildeOddTerm_of_not_lt {r₁ r₂ : ℝ} (n : ℕ) {x s : ℝ} (hxs : ¬ |x| < s) :
    tildeOddTerm r₁ r₂ n x s = 0 := by
  simp [tildeOddTerm_def, hxs]

@[simp]
theorem tildeEvenTerm_of_lt {r₁ r₂ : ℝ} (n : ℕ) {x s : ℝ} (hxs : |x| < s) :
    tildeEvenTerm r₁ r₂ n x s =
      (r₁ * r₂) ^ (n + 1) / (2 * 2 ^ (2 * n + 1) * ((n ! : ℝ) * ((n + 1)! : ℝ))) *
        (s + x) ^ (n + 1) * (s - x) ^ n := by
  simp [tildeEvenTerm_def, hxs]

@[simp]
theorem tildeEvenTerm_of_not_lt {r₁ r₂ : ℝ} (n : ℕ) {x s : ℝ} (hxs : ¬ |x| < s) :
    tildeEvenTerm r₁ r₂ n x s = 0 := by
  simp [tildeEvenTerm_def, hxs]

theorem tildeOddTerm_zero {r₁ r₂ x s : ℝ} (hxs : |x| < s) :
    tildeOddTerm r₁ r₂ 0 x s = r₁ / 2 := by
  rw [tildeOddTerm_of_lt 0 hxs]
  norm_num

theorem tildeEvenTerm_zero {r₁ r₂ x s : ℝ} (hxs : |x| < s) :
    tildeEvenTerm r₁ r₂ 0 x s = r₁ * r₂ / 4 * (s + x) := by
  rw [tildeEvenTerm_of_lt 0 hxs]
  norm_num [Nat.factorial]

/-! ### Exact net-distance and transit-length continuous densities -/

/-- Continuous part of the net-distance probability density `p_{X_A}(x, s)` on `|x| < s`. -/
def netDistDensityA (α β x s : ℝ) : ℝ :=
  Set.indicator {y : ℝ | |y| < s}
    (fun y ↦
      mocFactorA α β y s *
        (α / 2 * Real.besselI 0 (√(α * β * (s + y) * (s - y))) +
          1 / 2 * √(α * β * (s + y) / (s - y)) *
            Real.besselI 1 (√(α * β * (s + y) * (s - y)))))
    x

theorem netDistDensityA_def (α β x s : ℝ) :
    netDistDensityA α β x s =
      Set.indicator {y : ℝ | |y| < s}
        (fun y ↦
          mocFactorA α β y s *
            (α / 2 * Real.besselI 0 (√(α * β * (s + y) * (s - y))) +
              1 / 2 * √(α * β * (s + y) / (s - y)) *
                Real.besselI 1 (√(α * β * (s + y) * (s - y)))))
        x := by
  unfold netDistDensityA; rfl

/-- Continuous part of the net-distance probability density `p_{X_B}(x, s)` on `|x| < s`. -/
def netDistDensityB (α β x s : ℝ) : ℝ :=
  Set.indicator {y : ℝ | |y| < s}
    (fun y ↦
      mocFactorB α β y s *
        (β / 2 * Real.besselI 0 (√(α * β * (s + y) * (s - y))) +
          1 / 2 * √(α * β * (s - y) / (s + y)) *
            Real.besselI 1 (√(α * β * (s + y) * (s - y)))))
    x

theorem netDistDensityB_def (α β x s : ℝ) :
    netDistDensityB α β x s =
      Set.indicator {y : ℝ | |y| < s}
        (fun y ↦
          mocFactorB α β y s *
            (β / 2 * Real.besselI 0 (√(α * β * (s + y) * (s - y))) +
              1 / 2 * √(α * β * (s - y) / (s + y)) *
                Real.besselI 1 (√(α * β * (s + y) * (s - y)))))
        x := by
  unfold netDistDensityB; rfl

/-- Continuous part of `f_{A|A}(ℓ, s)` on `(0, s)` (with corrected cutoff `ℓ ∈ (0, s)`). -/
def transitDensityAA (α β ℓ s : ℝ) : ℝ :=
  Set.indicator (Ioo 0 s)
    (fun t ↦
      Real.exp (-α * t - β * (s - t)) *
        (α * Real.besselI 0 (2 * √(α * β * t * (s - t))) +
          √(α * β * t / (s - t)) * Real.besselI 1 (2 * √(α * β * t * (s - t)))))
    ℓ

theorem transitDensityAA_def (α β ℓ s : ℝ) :
    transitDensityAA α β ℓ s =
      Set.indicator (Ioo 0 s)
        (fun t ↦
          Real.exp (-α * t - β * (s - t)) *
            (α * Real.besselI 0 (2 * √(α * β * t * (s - t))) +
              √(α * β * t / (s - t)) * Real.besselI 1 (2 * √(α * β * t * (s - t)))))
        ℓ := by
  unfold transitDensityAA; rfl

/-- Continuous part of `f_{A|B}(ℓ, s)` on `(0, s)` (with corrected cutoff `ℓ ∈ (0, s)`). -/
def transitDensityAB (α β ℓ s : ℝ) : ℝ :=
  Set.indicator (Ioo 0 s)
    (fun t ↦
      Real.exp (-α * t - β * (s - t)) *
        (β * Real.besselI 0 (2 * √(α * β * t * (s - t))) +
          √(α * β * (s - t) / t) * Real.besselI 1 (2 * √(α * β * t * (s - t)))))
    ℓ

theorem transitDensityAB_def (α β ℓ s : ℝ) :
    transitDensityAB α β ℓ s =
      Set.indicator (Ioo 0 s)
        (fun t ↦
          Real.exp (-α * t - β * (s - t)) *
            (β * Real.besselI 0 (2 * √(α * β * t * (s - t))) +
              √(α * β * (s - t) / t) * Real.besselI 1 (2 * √(α * β * t * (s - t)))))
        ℓ := by
  unfold transitDensityAB; rfl

/-- Continuous part of the mixed transit-length density
`f_A(ℓ, s) = ω f_{A|A} + (1 - ω) f_{A|B}`. -/
def transitDensityA (α β ω ℓ s : ℝ) : ℝ :=
  ω * transitDensityAA α β ℓ s + (1 - ω) * transitDensityAB α β ℓ s

theorem transitDensityA_def (α β ω ℓ s : ℝ) :
    transitDensityA α β ω ℓ s =
      ω * transitDensityAA α β ℓ s + (1 - ω) * transitDensityAB α β ℓ s := by
  unfold transitDensityA; rfl

@[simp]
theorem transitDensityAA_of_mem {α β ℓ s : ℝ} (hℓ : ℓ ∈ Ioo 0 s) :
    transitDensityAA α β ℓ s =
      Real.exp (-α * ℓ - β * (s - ℓ)) *
        (α * Real.besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) +
          √(α * β * ℓ / (s - ℓ)) * Real.besselI 1 (2 * √(α * β * ℓ * (s - ℓ)))) :=
  Set.indicator_of_mem hℓ _

@[simp]
theorem transitDensityAA_of_notMem {α β ℓ s : ℝ} (hℓ : ℓ ∉ Ioo 0 s) :
    transitDensityAA α β ℓ s = 0 :=
  Set.indicator_of_notMem hℓ _

@[simp]
theorem transitDensityAB_of_mem {α β ℓ s : ℝ} (hℓ : ℓ ∈ Ioo 0 s) :
    transitDensityAB α β ℓ s =
      Real.exp (-α * ℓ - β * (s - ℓ)) *
        (β * Real.besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) +
          √(α * β * (s - ℓ) / ℓ) * Real.besselI 1 (2 * √(α * β * ℓ * (s - ℓ)))) :=
  Set.indicator_of_mem hℓ _

@[simp]
theorem transitDensityAB_of_notMem {α β ℓ s : ℝ} (hℓ : ℓ ∉ Ioo 0 s) :
    transitDensityAB α β ℓ s = 0 :=
  Set.indicator_of_notMem hℓ _

@[simp]
theorem transitDensityA_of_notMem {α β ω ℓ s : ℝ} (hℓ : ℓ ∉ Ioo 0 s) :
    transitDensityA α β ω ℓ s = 0 := by
  simp [transitDensityA_def, hℓ]

/-- Nonnegativity of `transitDensityAA` for nonnegative rate `α ≥ 0`. -/
theorem transitDensityAA_nonneg {α : ℝ} (hα : 0 ≤ α) (β ℓ s : ℝ) :
    0 ≤ transitDensityAA α β ℓ s := by
  by_cases hℓ : ℓ ∈ Ioo 0 s
  · rw [transitDensityAA_of_mem hℓ]
    have harg : 0 ≤ 2 * √(α * β * ℓ * (s - ℓ)) := by positivity
    have hI0 : 0 ≤ Real.besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) :=
      (Real.besselI_zero_left_pos _).le
    have hI1 : 0 ≤ Real.besselI 1 (2 * √(α * β * ℓ * (s - ℓ))) := by
      rcases harg.eq_or_lt with hz | hz
      · rw [← hz, Real.besselI_zero]; simp
      · exact (Real.besselI_pos (ν := 1) (by norm_num) hz).le
    have hsqrt : 0 ≤ √(α * β * ℓ / (s - ℓ)) := Real.sqrt_nonneg _
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (mul_nonneg hα hI0) (mul_nonneg hsqrt hI1))
  · simp [hℓ]

/-- Nonnegativity of `transitDensityAB` for nonnegative rate `β ≥ 0`. -/
theorem transitDensityAB_nonneg (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) (ℓ s : ℝ) :
    0 ≤ transitDensityAB α β ℓ s := by
  by_cases hℓ : ℓ ∈ Ioo 0 s
  · rw [transitDensityAB_of_mem hℓ]
    have harg : 0 ≤ 2 * √(α * β * ℓ * (s - ℓ)) := by positivity
    have hI0 : 0 ≤ Real.besselI 0 (2 * √(α * β * ℓ * (s - ℓ))) :=
      (Real.besselI_zero_left_pos _).le
    have hI1 : 0 ≤ Real.besselI 1 (2 * √(α * β * ℓ * (s - ℓ))) := by
      rcases harg.eq_or_lt with hz | hz
      · rw [← hz, Real.besselI_zero]; simp
      · exact (Real.besselI_pos (ν := 1) (by norm_num) hz).le
    have hsqrt : 0 ≤ √(α * β * (s - ℓ) / ℓ) := Real.sqrt_nonneg _
    exact mul_nonneg (Real.exp_nonneg _)
      (add_nonneg (mul_nonneg hβ hI0) (mul_nonneg hsqrt hI1))
  · simp [hℓ]

/-- Nonnegativity of `transitDensityA` for `α, β ≥ 0` and `ω ∈ [0, 1]`. -/
theorem transitDensityA_nonneg {α β ω : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (ℓ s : ℝ) :
    0 ≤ transitDensityA α β ω ℓ s := by
  rw [transitDensityA_def]
  exact add_nonneg (mul_nonneg hω0 (transitDensityAA_nonneg hα β ℓ s))
    (mul_nonneg (sub_nonneg.mpr hω1) (transitDensityAB_nonneg α hβ ℓ s))

/-- Measurability of `transitDensityAA α β · s`. -/
@[fun_prop]
theorem measurable_transitDensityAA (α β s : ℝ) :
    Measurable (fun ℓ ↦ transitDensityAA α β ℓ s) := by
  have hm : Measurable (fun t : ℝ ↦
      Real.exp (-α * t - β * (s - t)) *
        (α * Real.besselI 0 (2 * √(α * β * t * (s - t))) +
          √(α * β * t / (s - t)) * Real.besselI 1 (2 * √(α * β * t * (s - t))))) := by
    have harg : Measurable (fun t : ℝ ↦ 2 * √(α * β * t * (s - t))) :=
      (Real.continuous_sqrt.measurable.comp (by fun_prop)).const_mul 2
    have h0 : Measurable (Real.besselI 0) :=
      (by simpa using Real.continuous_besselI_natCast 0 : Continuous (Real.besselI 0)).measurable
    have h1 : Measurable (Real.besselI 1) :=
      (by simpa using Real.continuous_besselI_natCast 1 : Continuous (Real.besselI 1)).measurable
    have hI0 : Measurable (fun t : ℝ ↦ Real.besselI 0 (2 * √(α * β * t * (s - t)))) :=
      h0.comp harg
    have hI1 : Measurable (fun t : ℝ ↦ Real.besselI 1 (2 * √(α * β * t * (s - t)))) :=
      h1.comp harg
    have hsqrt : Measurable (fun t : ℝ ↦ √(α * β * t / (s - t))) :=
      Real.continuous_sqrt.measurable.comp (by fun_prop)
    exact (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-α * t - β * (s - t))).mul
      ((hI0.const_mul α).add (hsqrt.mul hI1))
  simpa only [funext fun ℓ ↦ transitDensityAA_def α β ℓ s] using hm.indicator measurableSet_Ioo

/-- Measurability of `transitDensityAB α β · s`. -/
@[fun_prop]
theorem measurable_transitDensityAB (α β s : ℝ) :
    Measurable (fun ℓ ↦ transitDensityAB α β ℓ s) := by
  have hm : Measurable (fun t : ℝ ↦
      Real.exp (-α * t - β * (s - t)) *
        (β * Real.besselI 0 (2 * √(α * β * t * (s - t))) +
          √(α * β * (s - t) / t) * Real.besselI 1 (2 * √(α * β * t * (s - t))))) := by
    have harg : Measurable (fun t : ℝ ↦ 2 * √(α * β * t * (s - t))) :=
      (Real.continuous_sqrt.measurable.comp (by fun_prop)).const_mul 2
    have h0 : Measurable (Real.besselI 0) :=
      (by simpa using Real.continuous_besselI_natCast 0 : Continuous (Real.besselI 0)).measurable
    have h1 : Measurable (Real.besselI 1) :=
      (by simpa using Real.continuous_besselI_natCast 1 : Continuous (Real.besselI 1)).measurable
    have hI0 : Measurable (fun t : ℝ ↦ Real.besselI 0 (2 * √(α * β * t * (s - t)))) :=
      h0.comp harg
    have hI1 : Measurable (fun t : ℝ ↦ Real.besselI 1 (2 * √(α * β * t * (s - t)))) :=
      h1.comp harg
    have hsqrt : Measurable (fun t : ℝ ↦ √(α * β * (s - t) / t)) :=
      Real.continuous_sqrt.measurable.comp (by fun_prop)
    exact (by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-α * t - β * (s - t))).mul
      ((hI0.const_mul β).add (hsqrt.mul hI1))
  simpa only [funext fun ℓ ↦ transitDensityAB_def α β ℓ s] using hm.indicator measurableSet_Ioo

/-- Measurability of `transitDensityA α β ω · s`. -/
@[fun_prop]
theorem measurable_transitDensityA (α β ω s : ℝ) :
    Measurable (fun ℓ ↦ transitDensityA α β ω ℓ s) := by
  simp only [funext fun ℓ ↦ transitDensityA_def α β ω ℓ s]
  exact (measurable_transitDensityAA α β s).const_mul ω |>.add
    ((measurable_transitDensityAB α β s).const_mul (1 - ω))

/-- Continuity of `transitDensityAA α β · s` on the open interval `(0, s)`. -/
theorem continuousOn_transitDensityAA {s : ℝ} (α β : ℝ) :
    ContinuousOn (fun ℓ ↦ transitDensityAA α β ℓ s) (Ioo 0 s) := by
  refine ContinuousOn.congr ?_ (fun ℓ hℓ ↦ transitDensityAA_of_mem hℓ)
  have h0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have h1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
  have harg : Continuous (fun t : ℝ ↦ 2 * √(α * β * t * (s - t))) :=
    (Real.continuous_sqrt.comp (by fun_prop)).const_mul 2
  refine (Continuous.continuousOn (by fun_prop)).mul ?_
  refine (Continuous.continuousOn (h0.comp harg)).const_mul α |>.add ?_
  refine ContinuousOn.mul ?_ (Continuous.continuousOn (h1.comp harg))
  refine ContinuousOn.sqrt ?_
  exact (continuousOn_const.mul continuousOn_id).div (continuousOn_const.sub continuousOn_id)
    (fun t ht ↦ sub_ne_zero.mpr ht.2.ne')

/-- Continuity of `transitDensityAB α β · s` on the open interval `(0, s)`. -/
theorem continuousOn_transitDensityAB {s : ℝ} (α β : ℝ) :
    ContinuousOn (fun ℓ ↦ transitDensityAB α β ℓ s) (Ioo 0 s) := by
  refine ContinuousOn.congr ?_ (fun ℓ hℓ ↦ transitDensityAB_of_mem hℓ)
  have h0 : Continuous (Real.besselI 0) := by simpa using Real.continuous_besselI_natCast 0
  have h1 : Continuous (Real.besselI 1) := by simpa using Real.continuous_besselI_natCast 1
  have harg : Continuous (fun t : ℝ ↦ 2 * √(α * β * t * (s - t))) :=
    (Real.continuous_sqrt.comp (by fun_prop)).const_mul 2
  refine (Continuous.continuousOn (by fun_prop)).mul ?_
  refine (Continuous.continuousOn (h0.comp harg)).const_mul β |>.add ?_
  refine ContinuousOn.mul ?_ (Continuous.continuousOn (h1.comp harg))
  refine ContinuousOn.sqrt ?_
  exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div continuousOn_id
    (fun t ht ↦ ht.1.ne')

/-- Continuity of `transitDensityA α β ω · s` on the open interval `(0, s)`. -/
theorem continuousOn_transitDensityA {s : ℝ} (α β ω : ℝ) :
    ContinuousOn (fun ℓ ↦ transitDensityA α β ω ℓ s) (Ioo 0 s) := by
  simp only [funext fun ℓ ↦ transitDensityA_def α β ω ℓ s]
  exact ((continuousOn_transitDensityAA α β).const_mul ω).add
    ((continuousOn_transitDensityAB α β).const_mul (1 - ω))

/-- Full transit-length distribution starting in material `A`, combining the Dirac atom
`exp (-α * s) * δ_s` and the continuous density `transitDensityAA`. -/
def transitMeasureAA (α β s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-α * s)) • Measure.dirac s +
    volume.withDensity (fun ℓ ↦ ENNReal.ofReal (transitDensityAA α β ℓ s))

theorem transitMeasureAA_def (α β s : ℝ) :
    transitMeasureAA α β s =
      ENNReal.ofReal (Real.exp (-α * s)) • Measure.dirac s +
        volume.withDensity (fun ℓ ↦ ENNReal.ofReal (transitDensityAA α β ℓ s)) := by
  unfold transitMeasureAA; rfl

/-- Full transit-length distribution starting in material `B`, combining the Dirac atom
`exp (-β * s) * δ_0` and the continuous density `transitDensityAB`. -/
def transitMeasureAB (α β s : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-β * s)) • Measure.dirac 0 +
    volume.withDensity (fun ℓ ↦ ENNReal.ofReal (transitDensityAB α β ℓ s))

theorem transitMeasureAB_def (α β s : ℝ) :
    transitMeasureAB α β s =
      ENNReal.ofReal (Real.exp (-β * s)) • Measure.dirac 0 +
        volume.withDensity (fun ℓ ↦ ENNReal.ofReal (transitDensityAB α β ℓ s)) := by
  unfold transitMeasureAB; rfl

/-- Full transit-length distribution with starting probabilities `ω` in `A` and `1 - ω` in `B`. -/
def transitMeasureA (α β ω s : ℝ) : Measure ℝ :=
  ENNReal.ofReal ω • transitMeasureAA α β s +
    ENNReal.ofReal (1 - ω) • transitMeasureAB α β s

theorem transitMeasureA_def (α β ω s : ℝ) :
    transitMeasureA α β ω s =
      ENNReal.ofReal ω • transitMeasureAA α β s +
        ENNReal.ofReal (1 - ω) • transitMeasureAB α β s := by
  unfold transitMeasureA; rfl

/-! ### Asymptotic coordinate transform and skewed Gaussian approximations -/

/-- Nonlinear coordinate transformation `u(ℓ) = √ℓ - √(k * (s - ℓ))`. -/
@[expose] def uFromEll (k ℓ s : ℝ) : ℝ :=
  √ℓ - √(k * (s - ℓ))

theorem uFromEll_def (k ℓ s : ℝ) : uFromEll k ℓ s = √ℓ - √(k * (s - ℓ)) := by
  unfold uFromEll; rfl

/-- Inverse coordinate transformation `ℓ(u) = ((u + √(k * (1 + k) * s - k * u^2)) / (1 + k))^2`. -/
def ellFromU (k u s : ℝ) : ℝ :=
  ((u + √(k * (1 + k) * s - k * u ^ 2)) / (1 + k)) ^ 2

theorem ellFromU_def (k u s : ℝ) :
    ellFromU k u s = ((u + √(k * (1 + k) * s - k * u ^ 2)) / (1 + k)) ^ 2 := by
  unfold ellFromU; rfl

/-- Square-root asymptotic density `f̃_{A|A}(u, s)` in the `u`-coordinate on `[-√(k * s), √s]`. -/
def asympSqrtDensityUAA (α k CA u s : ℝ) : ℝ :=
  Set.indicator (Icc (-√(k * s)) (√s))
    (fun v ↦ CA * (ellFromU k v s / (k * (s - ellFromU k v s))) ^ (1 / 4 : ℝ) *
      √(α / π) * Real.exp (-α * v ^ 2))
    u

theorem asympSqrtDensityUAA_def (α k CA u s : ℝ) :
    asympSqrtDensityUAA α k CA u s =
      Set.indicator (Icc (-√(k * s)) (√s))
        (fun v ↦ CA * (ellFromU k v s / (k * (s - ellFromU k v s))) ^ (1 / 4 : ℝ) *
          √(α / π) * Real.exp (-α * v ^ 2))
        u := by
  unfold asympSqrtDensityUAA; rfl

/-- Square-root asymptotic density `f̃_{A|B}(u, s)` in the `u`-coordinate on `[-√(k * s), √s]`. -/
def asympSqrtDensityUAB (α k CB u s : ℝ) : ℝ :=
  Set.indicator (Icc (-√(k * s)) (√s))
    (fun v ↦ CB * (k * (s - ellFromU k v s) / ellFromU k v s) ^ (1 / 4 : ℝ) *
      √(α / π) * Real.exp (-α * v ^ 2))
    u

theorem asympSqrtDensityUAB_def (α k CB u s : ℝ) :
    asympSqrtDensityUAB α k CB u s =
      Set.indicator (Icc (-√(k * s)) (√s))
        (fun v ↦ CB * (k * (s - ellFromU k v s) / ellFromU k v s) ^ (1 / 4 : ℝ) *
          √(α / π) * Real.exp (-α * v ^ 2))
        u := by
  unfold asympSqrtDensityUAB; rfl

/-- Skew coefficient `b = ((2 * ω - 1) / 2) * √((1 + k) / (k * s))`. -/
def asympBCoeff (k ω s : ℝ) : ℝ :=
  (2 * ω - 1) / 2 * √((1 + k) / (k * s))

theorem asympBCoeff_def (k ω s : ℝ) :
    asympBCoeff k ω s = (2 * ω - 1) / 2 * √((1 + k) / (k * s)) := by
  unfold asympBCoeff; rfl

/-- Lower truncation bound `u_-` ensuring nonnegativity of `1 + b * u`. -/
def asympUMinus (k ω s : ℝ) : ℝ :=
  if 0 < asympBCoeff k ω s then max (-√(k * s)) (-1 / asympBCoeff k ω s) else -√(k * s)

theorem asympUMinus_def (k ω s : ℝ) :
    asympUMinus k ω s =
      if 0 < asympBCoeff k ω s then max (-√(k * s)) (-1 / asympBCoeff k ω s) else -√(k * s) := by
  unfold asympUMinus; rfl

/-- Upper truncation bound `u_+` ensuring nonnegativity of `1 + b * u`. -/
def asympUPlus (k ω s : ℝ) : ℝ :=
  if asympBCoeff k ω s < 0 then min (√s) (-1 / asympBCoeff k ω s) else √s

theorem asympUPlus_def (k ω s : ℝ) :
    asympUPlus k ω s =
      if asympBCoeff k ω s < 0 then min (√s) (-1 / asympBCoeff k ω s) else √s := by
  unfold asympUPlus; rfl

/-- Analytic normalization constant for `(1 + b * u) * √(α / π) * exp (-α * u^2)`
on `[u_-, u_+]`. -/
def asympNormConst (α uMinus uPlus b : ℝ) : ℝ :=
  2 / (TauCeti.Real.erf (√α * uPlus) - TauCeti.Real.erf (√α * uMinus) -
    b / √(π * α) * (Real.exp (-α * uPlus ^ 2) - Real.exp (-α * uMinus ^ 2)))

theorem asympNormConst_def (α uMinus uPlus b : ℝ) :
    asympNormConst α uMinus uPlus b =
      2 / (TauCeti.Real.erf (√α * uPlus) - TauCeti.Real.erf (√α * uMinus) -
        b / √(π * α) * (Real.exp (-α * uPlus ^ 2) - Real.exp (-α * uMinus ^ 2))) := by
  unfold asympNormConst; rfl

/-- Normalization constant `C_A` for `f^*_{A|A}` on `[-√(k * s), √s]`. -/
def asympNormCA (α k s : ℝ) : ℝ :=
  asympNormConst α (-√(k * s)) (√s) (asympBCoeff k 1 s)

theorem asympNormCA_def (α k s : ℝ) :
    asympNormCA α k s = asympNormConst α (-√(k * s)) (√s) (asympBCoeff k 1 s) := by
  unfold asympNormCA; rfl

/-- Normalization constant `C_B` for `f^*_{A|B}` on `[-√(k * s), √s]`. -/
def asympNormCB (α k s : ℝ) : ℝ :=
  asympNormConst α (-√(k * s)) (√s) (asympBCoeff k 0 s)

theorem asympNormCB_def (α k s : ℝ) :
    asympNormCB α k s = asympNormConst α (-√(k * s)) (√s) (asympBCoeff k 0 s) := by
  unfold asympNormCB; rfl

/-- Normalization constant `C` for the truncated combined asymptotic density `f^*_A`. -/
def asympNormC (α k ω s : ℝ) : ℝ :=
  asympNormConst α (asympUMinus k ω s) (asympUPlus k ω s) (asympBCoeff k ω s)

theorem asympNormC_def (α k ω s : ℝ) :
    asympNormC α k ω s =
      asympNormConst α (asympUMinus k ω s) (asympUPlus k ω s) (asympBCoeff k ω s) := by
  unfold asympNormC; rfl

/-- Linearized asymptotic density `f^*_A(u, s)` in the `u`-coordinate on `[u_-, u_+]`. -/
def asympLinearDensityU (α k ω u s : ℝ) : ℝ :=
  Set.indicator (Icc (asympUMinus k ω s) (asympUPlus k ω s))
    (fun v ↦ asympNormC α k ω s * (1 + asympBCoeff k ω s * v) * √(α / π) * Real.exp (-α * v ^ 2))
    u

theorem asympLinearDensityU_def (α k ω u s : ℝ) :
    asympLinearDensityU α k ω u s =
      Set.indicator (Icc (asympUMinus k ω s) (asympUPlus k ω s))
        (fun v ↦ asympNormC α k ω s * (1 + asympBCoeff k ω s * v) *
          √(α / π) * Real.exp (-α * v ^ 2))
        u := by
  unfold asympLinearDensityU; rfl

/-- Linearized asymptotic density `f^*_A` pulled back to transit-length coordinates `ℓ ∈ (0, s)`. -/
def asympLinearDensityEll (α β ω ℓ s : ℝ) : ℝ :=
  Set.indicator (Ioo 0 s)
    (fun t ↦
      asympLinearDensityU α (rateRatio α β) ω (uFromEll (rateRatio α β) t s) s *
        ((√(s - t) + √(rateRatio α β * t)) / (2 * √(t * (s - t)))))
    ℓ

theorem asympLinearDensityEll_def (α β ω ℓ s : ℝ) :
    asympLinearDensityEll α β ω ℓ s =
      Set.indicator (Ioo 0 s)
        (fun t ↦
          asympLinearDensityU α (rateRatio α β) ω (uFromEll (rateRatio α β) t s) s *
            ((√(s - t) + √(rateRatio α β * t)) / (2 * √(t * (s - t)))))
        ℓ := by
  unfold asympLinearDensityEll; rfl

end Papers.arxiv_2412_19359

end
