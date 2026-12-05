module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladan Jaguzović, "On Hollenbeck-Verbitsky
   conjecture for $4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$",
   arXiv:2408.17093, https://arxiv.org/abs/2408.17093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Core Definitions and Elementary Identities for `arxiv:2408.17093`

Defines the conjugate exponent, optimal Riesz and reverse-Riesz constants, two-term `s`-power mean,
two-variable reduction kernel `hvPhi`, one-variable boundary function `hvF`, critical-point
comparison functions `hvF1`, `hvF2`, monotonicity kernel `hvF1F2Kernel`, and logarithmic auxiliary
functions `hvPhi1`, `hvPhi2`, `hvOmega1`, `hvOmega2`, together with basic algebraic identities and
monotonicity of `powerMeanTwo` with respect to `s > 0`.

## Main declarations

* `Papers.arxiv_2408_17093.rieszConjExp`: conjugate exponent `p / (p - 1)`.
* `Papers.arxiv_2408_17093.rieszOptConst`, `Papers.arxiv_2408_17093.reverseRieszOptConst`:
  optimal constants `2^(1/s) / (2 cos (π / (2p)))` and `2^(1 - 1/s) cos (π / (2p))`.
* `Papers.arxiv_2408_17093.powerMeanTwo`, `Papers.arxiv_2408_17093.powerMeanTwo_mono`:
  two-term `s`-power mean `((|a|^s + |b|^s) / 2)^(1/s)` and monotonicity in `s > 0`.
* `Papers.arxiv_2408_17093.hvPhi`, `Papers.arxiv_2408_17093.hvF`,
  `Papers.arxiv_2408_17093.hvF1`, `Papers.arxiv_2408_17093.hvF2`,
  `Papers.arxiv_2408_17093.hvF1F2Kernel`, `Papers.arxiv_2408_17093.hvPhi1`,
  `Papers.arxiv_2408_17093.hvPhi2`, `Papers.arxiv_2408_17093.hvOmega1`,
  `Papers.arxiv_2408_17093.hvOmega2`: core analytic functions appearing in the paper.

## Source correspondence

Corresponds to
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`
(as retrieved, `arXiv:2408.17093`), Theorems 1–2 and Sections 2–3.

## Formalization Notes

None in this definitions module (Remark 2's stated monotonicity sign and constant discrepancies are
formalized alongside Theorem 2 in downstream modules).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_17093

/-! ### Exponents and Optimal Constants -/

/-- Conjugate exponent `s = p / (p - 1)`. -/
def rieszConjExp (p : ℝ) : ℝ := p / (p - 1)

theorem rieszConjExp_def : rieszConjExp = fun p : ℝ ↦ p / (p - 1) := by
  ext p
  rw [rieszConjExp]

@[simp]
theorem rieszConjExp_apply (p : ℝ) : rieszConjExp p = p / (p - 1) := by
  rw [rieszConjExp]

theorem rieszConjExp_involutive {p : ℝ} (hp : p ≠ 1) :
    rieszConjExp (rieszConjExp p) = p := by
  simp only [rieszConjExp_apply]
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  have h2 : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  rw [h2]
  field_simp

theorem div_rieszConjExp_eq_sub_one {p : ℝ} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    p / rieszConjExp p = p - 1 := by
  simp only [rieszConjExp_apply]
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp

theorem rieszConjExp_sub_one_mul {p : ℝ} (hp1 : p ≠ 1) :
    (rieszConjExp p - 1) * (p - 1) = 1 := by
  simp only [rieszConjExp_apply]
  have h1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  field_simp; ring

theorem rieszConjExp_mem_Ioo_two_four {p : ℝ} (hp1 : 4 / 3 < p) (hp2 : p < 2) :
    2 < rieszConjExp p ∧ rieszConjExp p < 4 := by
  simp only [rieszConjExp_apply]
  have hp1_pos : 0 < p - 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hp1_pos]; linarith
  · rw [div_lt_iff₀ hp1_pos]; linarith

theorem rieszConjExp_mem_Ioo_four_thirds_two {p : ℝ} (hp1 : 2 < p) (hp2 : p < 4) :
    4 / 3 < rieszConjExp p ∧ rieszConjExp p < 2 := by
  simp only [rieszConjExp_apply]
  have hp1_pos : 0 < p - 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hp1_pos]; linarith
  · rw [div_lt_iff₀ hp1_pos]; linarith

/-- Optimal constant `C_{s,p} = 2^(1/s) / (2 cos (π / (2p)))` for direct Riesz-type inequalities. -/
def rieszOptConst (s p : ℝ) : ℝ := (2 : ℝ) ^ (1 / s) / (2 * Real.cos (Real.pi / (2 * p)))

theorem rieszOptConst_def :
    rieszOptConst = fun s p : ℝ ↦ (2 : ℝ) ^ (1 / s) / (2 * Real.cos (Real.pi / (2 * p))) := by
  ext s p
  rw [rieszOptConst]

@[simp]
theorem rieszOptConst_apply (s p : ℝ) :
    rieszOptConst s p = (2 : ℝ) ^ (1 / s) / (2 * Real.cos (Real.pi / (2 * p))) := by
  rw [rieszOptConst]

/-- Optimal constant `2^(1 - 1/s) cos (π / (2p))` for reverse Riesz-type inequalities. -/
def reverseRieszOptConst (s p : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p))

theorem reverseRieszOptConst_def :
    reverseRieszOptConst =
      fun s p : ℝ ↦ (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) := by
  ext s p
  rw [reverseRieszOptConst]

@[simp]
theorem reverseRieszOptConst_apply (s p : ℝ) :
    reverseRieszOptConst s p = (2 : ℝ) ^ (1 - 1 / s) * Real.cos (Real.pi / (2 * p)) := by
  rw [reverseRieszOptConst]

theorem reverseRieszOptConst_eq_inv_rieszOptConst (s p : ℝ) :
    reverseRieszOptConst s p = (rieszOptConst s p)⁻¹ := by
  simp only [reverseRieszOptConst_apply, rieszOptConst_apply, inv_div]
  rw [show 1 - 1 / s = 1 + (-(1 / s)) by ring, Real.rpow_add zero_lt_two, Real.rpow_one,
    Real.rpow_neg zero_le_two]
  ring

theorem cos_pi_div_two_mul_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.cos (Real.pi / (2 * p)) := by
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) (by positivity), ?_⟩
  have hden : 0 < 2 * p := by positivity
  rw [div_lt_div_iff₀ hden zero_lt_two]
  nlinarith [Real.pi_pos]

theorem tan_pi_div_two_mul_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.tan (Real.pi / (2 * p)) := by
  rw [Real.tan_eq_sin_div_cos]
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) (cos_pi_div_two_mul_pos hp)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

theorem rieszOptConst_pos (s : ℝ) {p : ℝ} (hp : 1 < p) : 0 < rieszOptConst s p := by
  simp only [rieszOptConst_apply]
  exact div_pos (Real.rpow_pos_of_pos zero_lt_two _)
    (mul_pos zero_lt_two (cos_pi_div_two_mul_pos hp))

theorem reverseRieszOptConst_pos (s : ℝ) {p : ℝ} (hp : 1 < p) :
    0 < reverseRieszOptConst s p := by
  rw [reverseRieszOptConst_eq_inv_rieszOptConst]
  exact inv_pos.mpr (rieszOptConst_pos s hp)

/-! ### Two-Term `s`-Power Mean -/

/-- Two-term `s`-power mean `((|a|^s + |b|^s) / 2)^(1/s)`. -/
def powerMeanTwo (s a b : ℝ) : ℝ := ((|a| ^ s + |b| ^ s) / 2) ^ (1 / s)

theorem powerMeanTwo_def :
    powerMeanTwo = fun s a b : ℝ ↦ ((|a| ^ s + |b| ^ s) / 2) ^ (1 / s) := by
  ext s a b
  rw [powerMeanTwo]

@[simp]
theorem powerMeanTwo_apply (s a b : ℝ) :
    powerMeanTwo s a b = ((|a| ^ s + |b| ^ s) / 2) ^ (1 / s) := by
  rw [powerMeanTwo]

theorem powerMeanTwo_nonneg (s a b : ℝ) : 0 ≤ powerMeanTwo s a b := by
  simp only [powerMeanTwo_apply]
  exact Real.rpow_nonneg (by positivity) _

theorem two_rpow_mul_powerMeanTwo (s a b : ℝ) :
    (2 : ℝ) ^ (1 / s) * powerMeanTwo s a b = (|a| ^ s + |b| ^ s) ^ (1 / s) := by
  simp only [powerMeanTwo_apply]
  rw [← Real.mul_rpow zero_le_two (by positivity)]
  congr 1
  ring

theorem powerMeanTwo_rpow_div (s p a b : ℝ) :
    powerMeanTwo s a b ^ p = ((|a| ^ s + |b| ^ s) / 2) ^ (p / s) := by
  simp only [powerMeanTwo_apply]
  rw [← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The two-term power mean `s ↦ ((|a|^s + |b|^s)/2)^(1/s)` is nondecreasing for `s > 0`. -/
theorem powerMeanTwo_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (a b : ℝ) :
    powerMeanTwo s a b ≤ powerMeanTwo t a b := by
  simp only [powerMeanTwo_apply]
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hq : 1 ≤ t / s := (one_le_div hs).2 hst
  have hconv := convexOn_rpow hq
  have ha0 : (0 : ℝ) ≤ |a| ^ s := by positivity
  have hb0 : (0 : ℝ) ≤ |b| ^ s := by positivity
  have hj := hconv.2 ha0 hb0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hj
  have h1 : (1 / 2 : ℝ) * |a| ^ s + (1 / 2 : ℝ) * |b| ^ s = (|a| ^ s + |b| ^ s) / 2 := by ring
  have h2 : (1 / 2 : ℝ) * (|a| ^ s) ^ (t / s) + (1 / 2 : ℝ) * (|b| ^ s) ^ (t / s) =
      (|a| ^ t + |b| ^ t) / 2 := by
    rw [← Real.rpow_mul (abs_nonneg a), ← Real.rpow_mul (abs_nonneg b),
      mul_div_cancel₀ _ hs.ne']
    ring
  rw [h1, h2] at hj
  have hstep := Real.rpow_le_rpow (by positivity) hj (by positivity : (0 : ℝ) ≤ 1 / t)
  rw [← Real.rpow_mul (by positivity),
    show t / s * (1 / t) = 1 / s by field_simp [ht.ne']] at hstep
  exact hstep

/-! ### Reduction Kernels and Auxiliary Analytic Functions -/

/-- Two-variable polar reduction function `Φ(r, t)` for Hollenbeck–Verbitsky inequalities. -/
def hvPhi (r t p s : ℝ) : ℝ :=
  -(((1 + r ^ s) / 2) ^ (p / s)) +
    (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) /
      (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
    r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * Real.cos (t * p / 2)

theorem hvPhi_def :
    hvPhi = fun r t p s : ℝ ↦
      -(((1 + r ^ s) / 2) ^ (p / s)) +
        (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) /
          (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * Real.cos (t * p / 2) := by
  ext r t p s
  rw [hvPhi]

@[simp]
theorem hvPhi_apply (r t p s : ℝ) :
    hvPhi r t p s =
      -(((1 + r ^ s) / 2) ^ (p / s)) +
        (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) /
          (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * Real.cos (t * p / 2) := by
  rw [hvPhi]

/-- One-variable `t = 0` boundary reduction function `F(r)`. -/
def hvF (r p s : ℝ) : ℝ :=
  -(((1 + r ^ s) / (2 * (1 + r) ^ s)) ^ (p / s)) +
    1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
    (Real.sqrt r / (1 + r)) ^ p * Real.tan (Real.pi / (2 * p))

theorem hvF_def :
    hvF = fun r p s : ℝ ↦
      -(((1 + r ^ s) / (2 * (1 + r) ^ s)) ^ (p / s)) +
        1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        (Real.sqrt r / (1 + r)) ^ p * Real.tan (Real.pi / (2 * p)) := by
  ext r p s
  rw [hvF]

@[simp]
theorem hvF_apply (r p s : ℝ) :
    hvF r p s =
      -(((1 + r ^ s) / (2 * (1 + r) ^ s)) ^ (p / s)) +
        1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        (Real.sqrt r / (1 + r)) ^ p * Real.tan (Real.pi / (2 * p)) := by
  rw [hvF]

theorem hvPhi_zero_eq_rpow_mul_hvF {r p s : ℝ} (hr : 0 ≤ r) (hs : s ≠ 0) :
    hvPhi r 0 p s = (1 + r) ^ p * hvF r p s := by
  simp only [hvPhi_apply, hvF_apply, Real.cos_zero, mul_one, zero_mul, zero_div]
  have hr1 : 0 < 1 + r := by linarith
  have h1 : 1 + r ^ 2 + 2 * r = (1 + r) ^ 2 := by ring
  have h2 : ((1 + r) ^ 2) ^ (p / 2) = (1 + r) ^ p := by
    rw [← Real.rpow_natCast (1 + r) 2, ← Real.rpow_mul hr1.le]
    congr 1
    ring
  have h3 : (1 + r) ^ p * (((1 + r ^ s) / (2 * (1 + r) ^ s)) ^ (p / s)) =
      ((1 + r ^ s) / 2) ^ (p / s) := by
    have hpow : (1 + r) ^ p = ((1 + r) ^ s) ^ (p / s) := by
      rw [← Real.rpow_mul hr1.le, mul_div_cancel₀ _ hs]
    rw [hpow, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    have hne : (1 + r) ^ s ≠ 0 := (Real.rpow_pos_of_pos hr1 _).ne'
    field_simp
  have h4 : (1 + r) ^ p * (Real.sqrt r / (1 + r)) ^ p = r ^ (p / 2) := by
    rw [← Real.mul_rpow hr1.le (by positivity), mul_div_cancel₀ _ hr1.ne',
      Real.sqrt_eq_rpow, ← Real.rpow_mul hr]
    congr 1
    ring
  rw [h1, h2, mul_sub, mul_add, mul_neg, h3, ← mul_assoc, h4]
  ring

/-- First critical-point comparison function `F₁(r)` (used for `0 ≤ r ≤ 1/2`). -/
def hvF1 (r p s : ℝ) : ℝ :=
  1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
    ((1 + r ^ s) / 2) ^ (p / s - 1) / (1 + r) ^ (p - 1) * ((1 - r ^ s) / (2 * (1 - r)))

theorem hvF1_def :
    hvF1 = fun r p s : ℝ ↦
      1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        ((1 + r ^ s) / 2) ^ (p / s - 1) / (1 + r) ^ (p - 1) *
          ((1 - r ^ s) / (2 * (1 - r))) := by
  ext r p s
  rw [hvF1]

@[simp]
theorem hvF1_apply (r p s : ℝ) :
    hvF1 r p s =
      1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        ((1 + r ^ s) / 2) ^ (p / s - 1) / (1 + r) ^ (p - 1) *
          ((1 - r ^ s) / (2 * (1 - r))) := by
  rw [hvF1]

/-- Second critical-point comparison function `F₂(r)` (used for `1/2 ≤ r ≤ 1`). -/
def hvF2 (r p s : ℝ) : ℝ :=
  1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
    Real.tan (Real.pi / (2 * p)) * r ^ (p / 2 - 1) / (1 + r) ^ (p - 1) *
      ((1 - r ^ s) / (2 * (1 - r ^ (s - 1))))

theorem hvF2_def :
    hvF2 = fun r p s : ℝ ↦
      1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        Real.tan (Real.pi / (2 * p)) * r ^ (p / 2 - 1) / (1 + r) ^ (p - 1) *
          ((1 - r ^ s) / (2 * (1 - r ^ (s - 1)))) := by
  ext r p s
  rw [hvF2]

@[simp]
theorem hvF2_apply (r p s : ℝ) :
    hvF2 r p s =
      1 / (2 ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        Real.tan (Real.pi / (2 * p)) * r ^ (p / 2 - 1) / (1 + r) ^ (p - 1) *
          ((1 - r ^ s) / (2 * (1 - r ^ (s - 1)))) := by
  rw [hvF2]

/-- Shared numerator polynomial/exponential kernel governing monotonicity of `F₁` and `F₂`. -/
def hvF1F2Kernel (r p s : ℝ) : ℝ :=
  p * (1 - r) * (r ^ s - 1) * (r ^ s - r) +
    2 * s * r * (r ^ (s - 1) - r ^ (s + 1)) + 2 * r * (r ^ (2 * s) - 1)

theorem hvF1F2Kernel_def :
    hvF1F2Kernel = fun r p s : ℝ ↦
      p * (1 - r) * (r ^ s - 1) * (r ^ s - r) +
        2 * s * r * (r ^ (s - 1) - r ^ (s + 1)) + 2 * r * (r ^ (2 * s) - 1) := by
  ext r p s
  rw [hvF1F2Kernel]

@[simp]
theorem hvF1F2Kernel_apply (r p s : ℝ) :
    hvF1F2Kernel r p s =
      p * (1 - r) * (r ^ s - 1) * (r ^ s - r) +
        2 * s * r * (r ^ (s - 1) - r ^ (s + 1)) + 2 * r * (r ^ (2 * s) - 1) := by
  rw [hvF1F2Kernel]

/-- Logarithmic function `φ₁(s)` encoding the sign of `F₁(1/2)` with `p = s / (s - 1)`. -/
def hvPhi1 (s : ℝ) : ℝ :=
  -(s - 1) * Real.log (2 ^ s - 1) + (s - 2) * Real.log (2 ^ s + 1) -
    s * Real.log (2 * Real.sin (Real.pi / (2 * s))) + Real.log 6

theorem hvPhi1_def :
    hvPhi1 = fun s : ℝ ↦
      -(s - 1) * Real.log (2 ^ s - 1) + (s - 2) * Real.log (2 ^ s + 1) -
        s * Real.log (2 * Real.sin (Real.pi / (2 * s))) + Real.log 6 := by
  ext s
  rw [hvPhi1]

@[simp]
theorem hvPhi1_apply (s : ℝ) :
    hvPhi1 s =
      -(s - 1) * Real.log (2 ^ s - 1) + (s - 2) * Real.log (2 ^ s + 1) -
        s * Real.log (2 * Real.sin (Real.pi / (2 * s))) + Real.log 6 := by
  rw [hvPhi1]

/-- Logarithmic function `φ₂(s)` encoding the sign of `F₂(1/2)` with `p = s / (s - 1)`. -/
def hvPhi2 (s : ℝ) : ℝ :=
  -s * Real.log 2 + Real.log (9 / 4) - 2 * s * Real.log (Real.sin (Real.pi / (2 * s))) -
    2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))) -
    2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2))

theorem hvPhi2_def :
    hvPhi2 = fun s : ℝ ↦
      -s * Real.log 2 + Real.log (9 / 4) - 2 * s * Real.log (Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2)) := by
  ext s
  rw [hvPhi2]

@[simp]
theorem hvPhi2_apply (s : ℝ) :
    hvPhi2 s =
      -s * Real.log 2 + Real.log (9 / 4) - 2 * s * Real.log (Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log (Real.cos (Real.pi / (2 * s)) / Real.sin (Real.pi / (2 * s))) -
        2 * (s - 1) * Real.log ((2 ^ s - 1) / (2 ^ s - 2)) := by
  rw [hvPhi2]

/-- Auxiliary trigonometric factor `ω₁(s)` in `(2^s + 1) s φ₁''(s)`. -/
def hvOmega1 (s : ℝ) : ℝ :=
  Real.pi ^ 2 / (4 * s ^ 2) * (2 ^ s + 1) * (Real.sin (Real.pi / (2 * s)))⁻¹ ^ 2

theorem hvOmega1_def :
    hvOmega1 = fun s : ℝ ↦
      Real.pi ^ 2 / (4 * s ^ 2) * (2 ^ s + 1) * (Real.sin (Real.pi / (2 * s)))⁻¹ ^ 2 := by
  ext s
  rw [hvOmega1]

@[simp]
theorem hvOmega1_apply (s : ℝ) :
    hvOmega1 s =
      Real.pi ^ 2 / (4 * s ^ 2) * (2 ^ s + 1) * (Real.sin (Real.pi / (2 * s)))⁻¹ ^ 2 := by
  rw [hvOmega1]

/-- Auxiliary exponential-logarithmic factor `ω₂(s)` in `(2^s + 1) s φ₁''(s)`. -/
def hvOmega2 (s : ℝ) : ℝ :=
  2 ^ s * (2 ^ s + 1) * s * Real.log 2 *
    (-4 ^ (s + 1) + 2 ^ (s + 1) * Real.log 2 +
      s * (2 ^ (2 * s + 1) * Real.log 2 + Real.log 4) -
      (4 ^ s + 1) * Real.log 8 + 4) / (4 ^ s - 1) ^ 2

theorem hvOmega2_def :
    hvOmega2 = fun s : ℝ ↦
      2 ^ s * (2 ^ s + 1) * s * Real.log 2 *
        (-4 ^ (s + 1) + 2 ^ (s + 1) * Real.log 2 +
          s * (2 ^ (2 * s + 1) * Real.log 2 + Real.log 4) -
          (4 ^ s + 1) * Real.log 8 + 4) / (4 ^ s - 1) ^ 2 := by
  ext s
  rw [hvOmega2]

@[simp]
theorem hvOmega2_apply (s : ℝ) :
    hvOmega2 s =
      2 ^ s * (2 ^ s + 1) * s * Real.log 2 *
        (-4 ^ (s + 1) + 2 ^ (s + 1) * Real.log 2 +
          s * (2 ^ (2 * s + 1) * Real.log 2 + Real.log 4) -
          (4 ^ s + 1) * Real.log 8 + 4) / (4 ^ s - 1) ^ 2 := by
  rw [hvOmega2]

end Papers.arxiv_2408_17093

end
