module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# HR4BP System Parameters, Nondimensional Units, and Hill Variation Series

This module formalizes the physical and nondimensional system parameters of the Hill Restricted
Four-Body Problem (HR4BP), the rational Fourier-power-series tables `d_p` and `c_{n,p}` of Hill's
variation orbit (HVO), and the variation-orbit series `hillVariationOrbit` (`arXiv:2402.19181`).

## Main declarations

- **System parameters and nondimensional units**: `massRatioMu`, `massRatioMu_pos`,
  `massRatioMu_lt_one`, `one_sub_massRatioMu`, `periodRatioM`, `periodRatioM_eq_div_sub`,
  `periodRatioM_pos`, `massRatioNu`, `massRatioNu_pos`, `massUnit`, `distUnit`, `distUnit_pos`,
  `timeUnitFromN0`, `timeUnitFromN`, `timeUnitFromN0_periodRatioM_eq_timeUnitFromN`.
- **HVO coefficient tables and Fourier-power series**: `hvoCoeffD`, `hvoCoeffC`, `hvoParamM`,
  `hvoParamM_pos`, `hvoFactorG0`, `hvoPolyD`, `hvoPolyD_pos_of_mem_Icc`, `hvoPolyD_hvoParamM_pos`,
  `hvoScaleA0`, `hvoScaleA0_pos`, `hvoCoeffB`, `hillVariationOrbit`.

## Source correspondence

- `2_1_H4EM.tex`: `\label{eqn:HR4BPPar}`, `\label{eqn:HR4BPND}`.
- `A1_HEOM.tex`: `\label{eqn:HVO}`,
  `\label{tab:HVOcnp}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19181

/-! ### System parameters and nondimensional units -/

section Parameters

/-- Primary mass ratio $\mu = m_2 / (m_1 + m_2)$ of the two primaries $P_1, P_2$. -/
noncomputable def massRatioMu (m1 m2 : ℝ) : ℝ :=
  m2 / (m1 + m2)

lemma massRatioMu_def (m1 m2 : ℝ) : massRatioMu m1 m2 = m2 / (m1 + m2) := by rfl

/-- When both primary masses $m_1, m_2$ are strictly positive, $\mu = m_2 / (m_1 + m_2) > 0$. -/
theorem massRatioMu_pos {m1 m2 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    0 < massRatioMu m1 m2 :=
  div_pos hm2 (add_pos hm1 hm2)

/-- When both primary masses $m_1, m_2$ are strictly positive, $\mu = m_2 / (m_1 + m_2) < 1$. -/
theorem massRatioMu_lt_one {m1 m2 : ℝ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    massRatioMu m1 m2 < 1 :=
  (div_lt_one (add_pos hm1 hm2)).mpr (by linarith)

/-- Complementary primary mass fraction $1 - \mu = m_1 / (m_1 + m_2)$ when $m_1 + m_2 \neq 0$. -/
theorem one_sub_massRatioMu {m1 m2 : ℝ} (h : m1 + m2 ≠ 0) :
    1 - massRatioMu m1 m2 = m1 / (m1 + m2) := by
  rw [massRatioMu_def]
  field_simp
  ring

/-- HR4BP synodic period-ratio parameter $m = (n_0 / n) / (1 - n_0 / n)$ defined from the mean
motions $n_0$ and $n$. -/
noncomputable def periodRatioM (n0 n : ℝ) : ℝ :=
  (n0 / n) / (1 - n0 / n)

lemma periodRatioM_def (n0 n : ℝ) : periodRatioM n0 n = (n0 / n) / (1 - n0 / n) := by rfl

/-- Equivalent simplified form $m = n_0 / (n - n_0)$ when $n \neq 0$. -/
theorem periodRatioM_eq_div_sub {n0 n : ℝ} (hn : n ≠ 0) :
    periodRatioM n0 n = n0 / (n - n0) := by
  rw [periodRatioM_def]
  by_cases hsub : n - n0 = 0
  · have hnn : n0 = n := by linarith
    simp [hnn, hn]
  · have h1 : 1 - n0 / n = (n - n0) / n := by
      field_simp
    rw [h1, div_div_div_cancel_right₀ hn]

/-- Positivity of $m = (n_0 / n) / (1 - n_0 / n)$ when $0 < n_0 < n$. -/
theorem periodRatioM_pos {n0 n : ℝ} (hn0 : 0 < n0) (hn : n0 < n) :
    0 < periodRatioM n0 n := by
  rw [periodRatioM_eq_div_sub (by linarith)]
  exact div_pos hn0 (by linarith)

/-- Mass ratio $\nu = (m_1 + m_2) / m_0$ of the combined primary pair relative to the large body
$P_0$. -/
noncomputable def massRatioNu (m0 m1 m2 : ℝ) : ℝ :=
  (m1 + m2) / m0

lemma massRatioNu_def (m0 m1 m2 : ℝ) : massRatioNu m0 m1 m2 = (m1 + m2) / m0 := by rfl

/-- Positivity of $\nu = (m_1 + m_2) / m_0$ for positive masses $m_0, m_1, m_2 > 0$. -/
theorem massRatioNu_pos {m0 m1 m2 : ℝ} (hm0 : 0 < m0) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    0 < massRatioNu m0 m1 m2 :=
  div_pos (add_pos hm1 hm2) hm0

/-- Nondimensional HR4BP mass unit $1\,\mathrm{MU} = m_0$. -/
def massUnit (m0 : ℝ) : ℝ :=
  m0

lemma massUnit_def (m0 : ℝ) : massUnit m0 = m0 := by rfl

@[simp]
lemma massUnit_zero : massUnit 0 = 0 := by rfl

/-- Nondimensional HR4BP distance unit $1\,\mathrm{DU} = a_0 d_a \nu^{1/3}$. -/
noncomputable def distUnit (a0 da nu : ℝ) : ℝ :=
  a0 * da * nu ^ ((1 : ℝ) / 3)

lemma distUnit_def (a0 da nu : ℝ) : distUnit a0 da nu = a0 * da * nu ^ ((1 : ℝ) / 3) := by rfl

/-- Positivity of $1\,\mathrm{DU} = a_0 d_a \nu^{1/3}$ when $a_0, d_a, \nu > 0$. -/
theorem distUnit_pos {a0 da nu : ℝ} (ha0 : 0 < a0) (hda : 0 < da) (hnu : 0 < nu) :
    0 < distUnit a0 da nu :=
  mul_pos (mul_pos ha0 hda) (Real.rpow_pos_of_pos hnu _)

/-- Nondimensional HR4BP time unit $1\,\mathrm{TU} = m / n_0$ expressed via $n_0$. -/
noncomputable def timeUnitFromN0 (m n0 : ℝ) : ℝ :=
  m / n0

lemma timeUnitFromN0_def (m n0 : ℝ) : timeUnitFromN0 m n0 = m / n0 := by rfl

/-- Nondimensional HR4BP time unit $1\,\mathrm{TU} = (1 + m) / n$ expressed via $n$. -/
noncomputable def timeUnitFromN (m n : ℝ) : ℝ :=
  (1 + m) / n

lemma timeUnitFromN_def (m n : ℝ) : timeUnitFromN m n = (1 + m) / n := by rfl

/-- Equivalence of the two HR4BP time-unit formulas $m / n_0 = (1 + m) / n$ at
$m = (n_0 / n) / (1 - n_0 / n)$ whenever $n_0 \neq 0$, $n \neq 0$, and $n_0 \neq n$. -/
theorem timeUnitFromN0_periodRatioM_eq_timeUnitFromN {n0 n : ℝ}
    (hn0 : n0 ≠ 0) (hn : n ≠ 0) (hdiff : n0 ≠ n) :
    timeUnitFromN0 (periodRatioM n0 n) n0 = timeUnitFromN (periodRatioM n0 n) n := by
  have hsub : n - n0 ≠ 0 := sub_ne_zero.mpr hdiff.symm
  rw [timeUnitFromN0_def, timeUnitFromN_def, periodRatioM_eq_div_sub hn]
  field_simp
  ring

end Parameters

/-! ### Hill variation orbit coefficients and Fourier-power series -/

section Series

/-- Rational expansion coefficients $d_p$ ($0 \le p \le 9$, zero for $p \ge 10$) of the Hill
variation orbit scale factor $a_0(m)$. -/
noncomputable def hvoCoeffD : ℕ → ℝ
  | 0 => 1
  | 1 => -8 / 9
  | 2 => 133 / 162
  | 3 => -1264 / 2187
  | 4 => 3319421 / 5038848
  | 5 => -13366211 / 11337408
  | 6 => 2028830887 / 2448880128
  | 7 => -4682845907 / 5509980288
  | 8 => 19228022393021 / 12694994583552
  | 9 => -5982128249099224247 / 3119921868853739520
  | _ => 0

@[simp] lemma hvoCoeffD_zero : hvoCoeffD 0 = 1 := by rfl
@[simp] lemma hvoCoeffD_one : hvoCoeffD 1 = -8 / 9 := by rfl
@[simp] lemma hvoCoeffD_two : hvoCoeffD 2 = 133 / 162 := by rfl
@[simp] lemma hvoCoeffD_three : hvoCoeffD 3 = -1264 / 2187 := by rfl
@[simp] lemma hvoCoeffD_four : hvoCoeffD 4 = 3319421 / 5038848 := by rfl
@[simp] lemma hvoCoeffD_five : hvoCoeffD 5 = -13366211 / 11337408 := by rfl
@[simp] lemma hvoCoeffD_six : hvoCoeffD 6 = 2028830887 / 2448880128 := by rfl
@[simp] lemma hvoCoeffD_seven : hvoCoeffD 7 = -4682845907 / 5509980288 := by rfl
@[simp] lemma hvoCoeffD_eight : hvoCoeffD 8 = 19228022393021 / 12694994583552 := by rfl
@[simp] lemma hvoCoeffD_nine :
    hvoCoeffD 9 = -5982128249099224247 / 3119921868853739520 := by rfl

/-- Vanishing of $d_p$ beyond the truncation order $P = 9$. -/
theorem hvoCoeffD_of_ge_ten {p : ℕ} (hp : 10 ≤ p) : hvoCoeffD p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rfl

/-- Rational Fourier-power coefficients $c_{n,p}$ of the Hill variation orbit for
$n \in \{-4, -3, -2, -1, 1, 2, 3, 4\}$ and $2 \le p \le 9$, and $0$ otherwise. -/
noncomputable def hvoCoeffC (n : ℤ) : ℕ → ℝ
  | 2 =>
    if n = -1 then -19 / 16
    else if n = 1 then 3 / 16
    else 0
  | 3 =>
    if n = -1 then -7 / 8
    else if n = 1 then 3 / 8
    else 0
  | 4 =>
    if n = -1 then 11 / 144
    else if n = 1 then 7 / 48
    else if n = 2 then 25 / 256
    else 0
  | 5 =>
    if n = -2 then 23 / 640
    else if n = -1 then 5 / 36
    else if n = 1 then -1 / 6
    else if n = 2 then 553 / 1920
    else 0
  | 6 =>
    if n = -3 then 1 / 192
    else if n = -2 then 207 / 3200
    else if n = -1 then -661 / 82944
    else if n = 1 then -34589 / 110592
    else if n = 2 then 3743 / 14400
    else if n = 3 then 833 / 12288
    else 0
  | 7 =>
    if n = -3 then 5237 / 215040
    else if n = -2 then 1829 / 288000
    else if n = -1 then 374797 / 276480
    else if n = 1 then -22907 / 46080
    else if n = 2 then -28811 / 864000
    else if n = 3 then 27337 / 107520
    else 0
  | 8 =>
    if n = -4 then 23 / 6144
    else if n = -3 then 263713 / 7526400
    else if n = -2 then 124719 / 40960000
    else if n = -1 then 98804551 / 37324800
    else if n = 1 then -23804639 / 24883200
    else if n = 2 then -332659139 / 1105920000
    else if n = 3 then 5056291 / 15052800
    else if n = 4 then 3537 / 65536
    else 0
  | 9 =>
    if n = -4 then 507317 / 28901376
    else if n = -3 then 38042489 / 4741632000
    else if n = -2 then 48459451 / 604800000
    else if n = -1 then 300079583 / 373248000
    else if n = 1 then -102469631 / 124416000
    else if n = 2 then -4857480211 / 7257600000
    else if n = 3 then 472019353 / 4741632000
    else if n = 4 then 11705987 / 48168960
    else 0
  | _ => 0

@[simp] lemma hvoCoeffC_zero_right (n : ℤ) : hvoCoeffC n 0 = 0 := by rfl
@[simp] lemma hvoCoeffC_one_right (n : ℤ) : hvoCoeffC n 1 = 0 := by rfl
@[simp] lemma hvoCoeffC_neg_one_two : hvoCoeffC (-1) 2 = -19 / 16 := by rfl
@[simp] lemma hvoCoeffC_neg_one_three : hvoCoeffC (-1) 3 = -7 / 8 := by rfl
@[simp] lemma hvoCoeffC_one_two : hvoCoeffC 1 2 = 3 / 16 := by rfl
@[simp] lemma hvoCoeffC_one_three : hvoCoeffC 1 3 = 3 / 8 := by rfl

/-- Vanishing of $c_{n,p}$ for $p < 2$. -/
theorem hvoCoeffC_of_lt_two (n : ℤ) {p : ℕ} (hp : p < 2) : hvoCoeffC n p = 0 := by
  interval_cases p <;> rfl

/-- Vanishing of $c_{n,p}$ beyond the truncation order $P = 9$. -/
theorem hvoCoeffC_of_ge_ten (n : ℤ) {p : ℕ} (hp : 10 ≤ p) : hvoCoeffC n p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rfl

@[simp]
lemma hvoCoeffC_zero_left (p : ℕ) : hvoCoeffC 0 p = 0 := by
  match p with
  | 0 | 1 => rfl
  | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => norm_num [hvoCoeffC]
  | _ + 10 => rfl

/-- Vanishing of $c_{n,p}$ for $p < 4$ whenever $n \neq -1$ and $n \neq 1$. -/
theorem hvoCoeffC_eq_zero_of_lt_four {n : ℤ} (hn1 : n ≠ -1) (hn2 : n ≠ 1) {p : ℕ} (hp : p < 4) :
    hvoCoeffC n p = 0 := by
  interval_cases p <;> simp [hvoCoeffC, hn1, hn2]

/-- Wintner series parameter $M(m) = m / (1 - m / 3)$. -/
noncomputable def hvoParamM (m : ℝ) : ℝ :=
  m / (1 - m / 3)

lemma hvoParamM_def (m : ℝ) : hvoParamM m = m / (1 - m / 3) := by rfl

@[simp]
lemma hvoParamM_zero : hvoParamM 0 = 0 := by
  simp [hvoParamM_def]

/-- Positivity of $M(m) = m / (1 - m / 3)$ on the interval $0 < m < 3$. -/
theorem hvoParamM_pos {m : ℝ} (hm0 : 0 < m) (hm3 : m < 3) : 0 < hvoParamM m := by
  rw [hvoParamM_def]
  exact div_pos hm0 (by linarith)

/-- Nonnegativity of $M(m)$ for $0 \le m < 3$. -/
theorem hvoParamM_nonneg {m : ℝ} (hm0 : 0 ≤ m) (hm3 : m < 3) : 0 ≤ hvoParamM m := by
  rw [hvoParamM_def]
  exact div_nonneg hm0 (by linarith)

/-- On $m \le 1 / 2$ (with $m < 3$), $M(m) \le 3 / 5$. -/
theorem hvoParamM_le_three_fifths {m : ℝ} (hm : m ≤ 1 / 2) : hvoParamM m ≤ 3 / 5 := by
  rw [hvoParamM_def, div_le_iff₀ (by linarith)]
  linarith

/-- Leading fractional-power factor $g_0(M) = M^{2/3}$ of the Hill variation orbit scale $a_0$. -/
noncomputable def hvoFactorG0 (M : ℝ) : ℝ :=
  M ^ ((2 : ℝ) / 3)

lemma hvoFactorG0_def (M : ℝ) : hvoFactorG0 M = M ^ ((2 : ℝ) / 3) := by rfl

@[simp]
lemma hvoFactorG0_zero : hvoFactorG0 0 = 0 := by
  rw [hvoFactorG0_def]
  exact Real.zero_rpow (by norm_num)

/-- Positivity of $g_0(M) = M^{2/3}$ for $M > 0$. -/
theorem hvoFactorG0_pos {M : ℝ} (hM : 0 < M) : 0 < hvoFactorG0 M :=
  Real.rpow_pos_of_pos hM _

/-- Degree-$9$ polynomial series $\sum_{p=0}^9 d_p M^p$ in the Wintner parameter $M$. -/
noncomputable def hvoPolyD (M : ℝ) : ℝ :=
  ∑ p ∈ Finset.range 10, hvoCoeffD p * M ^ p

lemma hvoPolyD_def (M : ℝ) : hvoPolyD M = ∑ p ∈ Finset.range 10, hvoCoeffD p * M ^ p := by rfl

@[simp]
lemma hvoPolyD_zero : hvoPolyD 0 = 1 := by
  simp [hvoPolyD_def, Finset.sum_range_succ]

/-- Strict positivity of the polynomial factor $\sum_{p=0}^9 d_p M^p$ on $0 \le M \le 3 / 5$. -/
theorem hvoPolyD_pos_of_mem_Icc {M : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 3 / 5) :
    0 < hvoPolyD M := by
  rw [hvoPolyD_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hvoCoeffD_zero,
    hvoCoeffD_one, hvoCoeffD_two, hvoCoeffD_three, hvoCoeffD_four, hvoCoeffD_five,
    hvoCoeffD_six, hvoCoeffD_seven, hvoCoeffD_eight, hvoCoeffD_nine]
  have hM5 : M ^ 5 ≤ (3 / 5 : ℝ) ^ 5 := pow_le_pow_left₀ hM0 hM 5
  have h015 : 0 < 1 + (-8 / 9 : ℝ) * M + (-13366211 / 11337408 : ℝ) * M ^ 5 := by linarith
  have h23 : 0 ≤ (133 / 162 : ℝ) * M ^ 2 + (-1264 / 2187 : ℝ) * M ^ 3 := by
    have hlin : 0 ≤ (133 / 162 : ℝ) + (-1264 / 2187 : ℝ) * M := by linarith
    nlinarith [sq_nonneg M, mul_nonneg (sq_nonneg M) hlin]
  have h4 : 0 ≤ (3319421 / 5038848 : ℝ) * M ^ 4 := by positivity
  have h67 : 0 ≤ (2028830887 / 2448880128 : ℝ) * M ^ 6 +
      (-4682845907 / 5509980288 : ℝ) * M ^ 7 := by
    have hlin : 0 ≤ (2028830887 / 2448880128 : ℝ) + (-4682845907 / 5509980288 : ℝ) * M := by
      linarith
    have hpow : 0 ≤ M ^ 6 := by positivity
    have hprod : 0 ≤ M ^ 6 *
        ((2028830887 / 2448880128 : ℝ) + (-4682845907 / 5509980288 : ℝ) * M) :=
      mul_nonneg hpow hlin
    linarith [show M ^ 6 * ((2028830887 / 2448880128 : ℝ) + (-4682845907 / 5509980288 : ℝ) * M) =
      (2028830887 / 2448880128 : ℝ) * M ^ 6 + (-4682845907 / 5509980288 : ℝ) * M ^ 7 by ring]
  have h89 : 0 ≤ (19228022393021 / 12694994583552 : ℝ) * M ^ 8 +
      (-5982128249099224247 / 3119921868853739520 : ℝ) * M ^ 9 := by
    have hlin : 0 ≤ (19228022393021 / 12694994583552 : ℝ) +
        (-5982128249099224247 / 3119921868853739520 : ℝ) * M := by
      linarith
    have hpow : 0 ≤ M ^ 8 := by positivity
    have hprod : 0 ≤ M ^ 8 * ((19228022393021 / 12694994583552 : ℝ) +
        (-5982128249099224247 / 3119921868853739520 : ℝ) * M) :=
      mul_nonneg hpow hlin
    linarith [show M ^ 8 * ((19228022393021 / 12694994583552 : ℝ) +
        (-5982128249099224247 / 3119921868853739520 : ℝ) * M) =
      (19228022393021 / 12694994583552 : ℝ) * M ^ 8 +
        (-5982128249099224247 / 3119921868853739520 : ℝ) * M ^ 9 by ring]
  linarith

/-- Strict positivity of `hvoPolyD (hvoParamM m)` for $0 \le m \le 1 / 2$. -/
theorem hvoPolyD_hvoParamM_pos_of_nonneg {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 2) :
    0 < hvoPolyD (hvoParamM m) :=
  hvoPolyD_pos_of_mem_Icc (hvoParamM_nonneg hm0 (by linarith)) (hvoParamM_le_three_fifths hm)

/-- Strict positivity of `hvoPolyD (hvoParamM m)` on the physical interval $0 < m \le 1 / 2$. -/
theorem hvoPolyD_hvoParamM_pos {m : ℝ} (hm0 : 0 < m) (hm : m ≤ 1 / 2) :
    0 < hvoPolyD (hvoParamM m) :=
  hvoPolyD_hvoParamM_pos_of_nonneg hm0.le hm

/-- Hill variation orbit scale factor $a_0(m) = g_0(M(m)) \sum_{p=0}^9 d_p M(m)^p$. -/
noncomputable def hvoScaleA0 (m : ℝ) : ℝ :=
  hvoFactorG0 (hvoParamM m) * hvoPolyD (hvoParamM m)

lemma hvoScaleA0_def (m : ℝ) :
    hvoScaleA0 m = hvoFactorG0 (hvoParamM m) * hvoPolyD (hvoParamM m) := by rfl

@[simp]
lemma hvoScaleA0_zero : hvoScaleA0 0 = 0 := by
  simp [hvoScaleA0_def]

/-- Strict positivity of $a_0(m)$ on the physical interval $0 < m \le 1 / 2$ (covering the
Sun--Earth--Moon parameter $m = 0.0808$). -/
theorem hvoScaleA0_pos {m : ℝ} (hm0 : 0 < m) (hm : m ≤ 1 / 2) :
    0 < hvoScaleA0 m :=
  mul_pos (hvoFactorG0_pos (hvoParamM_pos hm0 (by linarith))) (hvoPolyD_hvoParamM_pos hm0 hm)

/-- Hill variation orbit Fourier coefficient $b_n(m) = \sum_{p=0}^9 c_{n,p} M(m)^p$. -/
noncomputable def hvoCoeffB (n : ℤ) (m : ℝ) : ℝ :=
  ∑ p ∈ Finset.range 10, hvoCoeffC n p * hvoParamM m ^ p

lemma hvoCoeffB_def (n : ℤ) (m : ℝ) :
    hvoCoeffB n m = ∑ p ∈ Finset.range 10, hvoCoeffC n p * hvoParamM m ^ p := by rfl

@[simp]
lemma hvoCoeffB_zero_right (n : ℤ) : hvoCoeffB n 0 = 0 := by
  simp [hvoCoeffB_def, Finset.sum_range_succ]

@[simp]
lemma hvoCoeffB_zero_left (m : ℝ) : hvoCoeffB 0 m = 0 := by
  simp [hvoCoeffB_def]

/-- Planar Hill variation orbit displacement $\bar{\bm{\rho}}(\tau, m) \in \mathbb{R}^3$ in the
rotating $\mathcal{B}$-frame, summed over harmonics $n \in \{1, 2, 3, 4\}$. -/
noncomputable def hillVariationOrbit (τ m : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[∑ n ∈ Finset.Icc (1 : ℕ) 4,
      (hvoCoeffB (n : ℤ) m + hvoCoeffB (-(n : ℤ)) m) * Real.cos (2 * (n : ℝ) * τ),
    ∑ n ∈ Finset.Icc (1 : ℕ) 4,
      (hvoCoeffB (n : ℤ) m - hvoCoeffB (-(n : ℤ)) m) * Real.sin (2 * (n : ℝ) * τ),
    0]

lemma hillVariationOrbit_def (τ m : ℝ) :
    hillVariationOrbit τ m =
      !₂[∑ n ∈ Finset.Icc (1 : ℕ) 4,
          (hvoCoeffB (n : ℤ) m + hvoCoeffB (-(n : ℤ)) m) * Real.cos (2 * (n : ℝ) * τ),
        ∑ n ∈ Finset.Icc (1 : ℕ) 4,
          (hvoCoeffB (n : ℤ) m - hvoCoeffB (-(n : ℤ)) m) * Real.sin (2 * (n : ℝ) * τ),
        0] := by rfl

@[simp]
lemma hillVariationOrbit_apply_zero (τ m : ℝ) :
    hillVariationOrbit τ m 0 =
      ∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffB (n : ℤ) m + hvoCoeffB (-(n : ℤ)) m) * Real.cos (2 * (n : ℝ) * τ) := by rfl

@[simp]
lemma hillVariationOrbit_apply_one (τ m : ℝ) :
    hillVariationOrbit τ m 1 =
      ∑ n ∈ Finset.Icc (1 : ℕ) 4,
        (hvoCoeffB (n : ℤ) m - hvoCoeffB (-(n : ℤ)) m) * Real.sin (2 * (n : ℝ) * τ) := by rfl

@[simp]
lemma hillVariationOrbit_apply_two (τ m : ℝ) :
    hillVariationOrbit τ m 2 = 0 := by rfl

@[simp]
lemma hillVariationOrbit_zero_right (τ : ℝ) :
    hillVariationOrbit τ 0 = 0 := by
  ext i
  fin_cases i <;> simp

end Series

end Papers.arxiv_2402_19181

end
