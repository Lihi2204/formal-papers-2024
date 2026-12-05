module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaume de Haro, Llibert Aresté Saló, Supriya
   Pan, "Gravitational reheating formulas and bounds in oscillating backgrounds",
   arXiv:2411.01671 (v1), https://arxiv.org/abs/2411.01671. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01671.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Papers.arxiv_2411_01671.QuadraticAndEmaBounds
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# α-Attractor Slow-Roll and Reheating Bounds (Section III.B)

Formalizes the hyperbolic-tangent `α`-attractor derivative, first slow-roll parameter `ε`,
end-of-inflation condition `ε = 1`, Hubble rate `H_END`, and `n = 4, 8` numerical reheating
temperature bounds in Section III.B of `arXiv:2411.01671v1` ("Gravitational reheating formulas and
bounds in oscillating backgrounds" by J. de Haro, L. Aresté Saló, and S. Pan), under standard
Lean axioms.

## Main declarations

* `hasDerivAt_alphaAttractorPotential`, `alphaAttractor_logDeriv`, `alphaAttractor_slowRollEpsilon`
* `sinh_two_mul_sq_eq_tanh_sq`, `alphaAttractor_end_sinh_sq_iff`,
  `alphaAttractor_end_sinh_sq_ne_paper`, `alphaAttractor_end_tanh_sq_eq`
* `alphaAttractor_potential_end`, `alphaAttractor_hubble_end`
* `alphaAttractor_n4_temp_eq`, `alphaAttractor_n8_temp_eq`, `alphaAttractor_n4_n8_numerical`,
  `alphaAttractor_repaired_hubble_bounds`

## Source correspondence

* `main.tex` (`arXiv:2411.01671v1`), Section III.B
  (`main.tex:671-745`).

## Formalization notes

* `main.tex:677` prints `M_pl` instead of `M_pl ^ 4` in Eq. `(63)`; `alphaAttractorPotential` uses
  `M_pl ^ 4`.
* Eq. `(68)` (`main.tex:705`) prints `sinh²(2 φ_END / (√6 M_pl)) = 2 n² / 9`, whereas `ε = 1` gives
  `4 n² / 3` (`alphaAttractor_end_sinh_sq_iff`), yielding
  `tanh² = (3 + 2 n² - √(9 + 12 n²)) / (2 n²)`.
-/

public section

namespace Papers.arxiv_2411_01671

/-! ### Private Rational-Power and Numerical Helpers -/

private lemma rpow_div_lt_of_pow_lt {x y : ℝ} {p q : ℕ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 < q) (h : x ^ p < y ^ q) :
    x ^ ((p : ℝ) / q) < y := by
  have hpow : (x ^ ((p : ℝ) / q)) ^ q = x ^ p := by
    rw [← Real.rpow_natCast (x ^ ((p : ℝ) / q)) q, ← Real.rpow_mul hx,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hlt : (x ^ ((p : ℝ) / q)) ^ q < y ^ q := hpow.symm ▸ h
  exact lt_of_pow_lt_pow_left₀ q hy hlt

private lemma lt_rpow_div_of_pow_lt {x y : ℝ} {p q : ℕ}
    (hy : 0 ≤ y) (hq : 0 < q) (h : x ^ q < y ^ p) :
    x < y ^ ((p : ℝ) / q) := by
  have hpow : (y ^ ((p : ℝ) / q)) ^ q = y ^ p := by
    rw [← Real.rpow_natCast (y ^ ((p : ℝ) / q)) q, ← Real.rpow_mul hy,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'), Real.rpow_natCast]
  have hlt : x ^ q < (y ^ ((p : ℝ) / q)) ^ q := hpow.symm ▸ h
  exact lt_of_pow_lt_pow_left₀ q (Real.rpow_nonneg hy _) hlt

private lemma pow_div_lt_pow_div_of_nat {a b c d p q : ℕ}
    (hb : 0 < b) (hd : 0 < d) (h : a ^ p * d ^ q < c ^ q * b ^ p) :
    ((a : ℝ) / b) ^ p < ((c : ℝ) / d) ^ q := by
  rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private lemma alpha_c4_bounds :
    (2.079 * (10 : ℝ) ^ (-2 : ℝ)) < (3 * (10 : ℝ) ^ (-3 : ℝ)) ^ ((2 : ℝ) / 3) ∧
      (3 * (10 : ℝ) ^ (-3 : ℝ)) ^ ((2 : ℝ) / 3) < (2.081 * (10 : ℝ) ^ (-2 : ℝ)) := by
  have hlo : (2.079 * (10 : ℝ) ^ (-2 : ℝ)) = ((2079 : ℕ) : ℝ) / (10 ^ 5 : ℕ) := by norm_num
  have hhi : (2.081 * (10 : ℝ) ^ (-2 : ℝ)) = ((2081 : ℕ) : ℝ) / (10 ^ 5 : ℕ) := by norm_num
  have hb : (3 * (10 : ℝ) ^ (-3 : ℝ)) = ((3 : ℕ) : ℝ) / (10 ^ 3 : ℕ) := by norm_num
  rw [hlo, hhi, hb]
  refine ⟨lt_rpow_div_of_pow_lt (p := 2) (q := 3) (by positivity) (by norm_num) ?_,
    rpow_div_lt_of_pow_lt (p := 2) (q := 3) (by positivity) (by positivity) (by norm_num) ?_⟩
  · exact pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num)
  · exact pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num)

private lemma alpha_c8_bounds :
    (1.441 * (10 : ℝ) ^ (-2 : ℝ)) < (6 * (10 : ℝ) ^ (-4 : ℝ)) ^ ((4 : ℝ) / 7) ∧
      (6 * (10 : ℝ) ^ (-4 : ℝ)) ^ ((4 : ℝ) / 7) < (1.443 * (10 : ℝ) ^ (-2 : ℝ)) := by
  have hlo : (1.441 * (10 : ℝ) ^ (-2 : ℝ)) = ((1441 : ℕ) : ℝ) / (10 ^ 5 : ℕ) := by norm_num
  have hhi : (1.443 * (10 : ℝ) ^ (-2 : ℝ)) = ((1443 : ℕ) : ℝ) / (10 ^ 5 : ℕ) := by norm_num
  have hb : (6 * (10 : ℝ) ^ (-4 : ℝ)) = ((6 : ℕ) : ℝ) / (10 ^ 4 : ℕ) := by norm_num
  rw [hlo, hhi, hb]
  refine ⟨lt_rpow_div_of_pow_lt (p := 4) (q := 7) (by positivity) (by norm_num) ?_,
    rpow_div_lt_of_pow_lt (p := 4) (q := 7) (by positivity) (by positivity) (by norm_num) ?_⟩
  · exact pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num)
  · exact pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num)

/-! ### Section III.B: α-Attractor Slow-Roll and Reheating Bounds -/

/-- Exact derivative of `alphaAttractorPotential lam Mpl n` for `M_pl ≠ 0`. -/
theorem hasDerivAt_alphaAttractorPotential {lam Mpl : ℝ} {n : ℕ} (hM : Mpl ≠ 0) (φ : ℝ) :
    HasDerivAt (alphaAttractorPotential lam Mpl n)
      (2 * n * lam * Mpl ^ 3 *
        (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n - 1) /
        Real.cosh (φ / (Real.sqrt 6 * Mpl)) ^ 2) φ := by
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let y := φ / (Real.sqrt 6 * Mpl)
  have hu : HasDerivAt (fun x : ℝ ↦ x / (Real.sqrt 6 * Mpl)) (1 / (Real.sqrt 6 * Mpl)) φ := by
    simpa using (hasDerivAt_id φ).div_const (Real.sqrt 6 * Mpl)
  have htanh0 : HasDerivAt Real.tanh (1 / Real.cosh y ^ 2) y := by
    have hfun : Real.sinh / Real.cosh = Real.tanh :=
      funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
    have hdiv := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
    rw [hfun] at hdiv
    refine hdiv.congr_deriv ?_
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]
  have htanh : HasDerivAt (fun x : ℝ ↦ Real.tanh (x / (Real.sqrt 6 * Mpl)))
      ((1 / Real.cosh (φ / (Real.sqrt 6 * Mpl)) ^ 2) * (1 / (Real.sqrt 6 * Mpl))) φ :=
    HasDerivAt.comp (h₂ := Real.tanh) φ htanh0 hu
  have hinner : HasDerivAt (fun x : ℝ ↦ Real.sqrt 6 * Real.tanh (x / (Real.sqrt 6 * Mpl)))
      (1 / (Mpl * Real.cosh (φ / (Real.sqrt 6 * Mpl)) ^ 2)) φ := by
    refine (htanh.const_mul (Real.sqrt 6)).congr_deriv ?_
    field_simp [hs6, hM]
  have hpow : HasDerivAt
      (fun x : ℝ ↦ (Real.sqrt 6 * Real.tanh (x / (Real.sqrt 6 * Mpl))) ^ (2 * n))
      ((2 * n : ℕ) * (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n - 1) *
        (1 / (Mpl * Real.cosh (φ / (Real.sqrt 6 * Mpl)) ^ 2))) φ :=
    hinner.pow (2 * n)
  have hfull := (hpow.const_mul (lam * Mpl ^ 4)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (alphaAttractorPotential_apply lam Mpl n x).symm)
  refine hfull.congr_deriv ?_
  have hc : Real.cosh (φ / (Real.sqrt 6 * Mpl)) ≠ 0 := (Real.cosh_pos _).ne'
  push_cast
  field_simp [hM, hc]

/-- Logarithmic derivative `V'_n(φ) / V_n(φ) = 4 n / (√6 M_pl sinh (2 φ / (√6 M_pl)))`. -/
theorem alphaAttractor_logDeriv {lam Mpl φ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : lam ≠ 0)
    (hM : 0 < Mpl) (hφ : 0 < φ) :
    (2 * n * lam * Mpl ^ 3 *
        (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n - 1) /
        Real.cosh (φ / (Real.sqrt 6 * Mpl)) ^ 2) /
      alphaAttractorPotential lam Mpl n φ =
      4 * n / (Real.sqrt 6 * Mpl * Real.sinh (2 * φ / (Real.sqrt 6 * Mpl))) := by
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hu_pos : 0 < φ / (Real.sqrt 6 * Mpl) := div_pos hφ (mul_pos hs6_pos hM)
  have hc_pos : 0 < Real.cosh (φ / (Real.sqrt 6 * Mpl)) := Real.cosh_pos _
  have hs_pos : 0 < Real.sinh (φ / (Real.sqrt 6 * Mpl)) := Real.sinh_pos_iff.mpr hu_pos
  have hpow_split :
      (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n) =
      (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) ^ (2 * n - 1) *
        (Real.sqrt 6 * Real.tanh (φ / (Real.sqrt 6 * Mpl))) := by
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [h2n, pow_succ]
  have hsinh2 : Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) =
      2 * Real.sinh (φ / (Real.sqrt 6 * Mpl)) * Real.cosh (φ / (Real.sqrt 6 * Mpl)) := by
    rw [show 2 * φ / (Real.sqrt 6 * Mpl) = 2 * (φ / (Real.sqrt 6 * Mpl)) by ring,
      Real.sinh_two_mul]
  rw [alphaAttractorPotential_apply, hpow_split, hsinh2, Real.tanh_eq_sinh_div_cosh]
  have hpow_ne : (Real.sqrt 6 * (Real.sinh (φ / (Real.sqrt 6 * Mpl)) /
      Real.cosh (φ / (Real.sqrt 6 * Mpl)))) ^ (2 * n - 1) ≠ 0 := by
    have h : 0 < Real.sqrt 6 * (Real.sinh (φ / (Real.sqrt 6 * Mpl)) /
        Real.cosh (φ / (Real.sqrt 6 * Mpl))) := by positivity
    exact (pow_pos h _).ne'
  field_simp [hlam, hM.ne', hs6_pos.ne', hc_pos.ne', hs_pos.ne', hpow_ne]
  ring

/-- Exact first slow-roll parameter for `alphaAttractorPotential`:
`ε = 4 * n ^ 2 / (3 * sinh (2 * φ / (√6 * M_pl)) ^ 2)`. -/
theorem alphaAttractor_slowRollEpsilon {lam Mpl φ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : lam ≠ 0)
    (hM : 0 < Mpl) (hφ : 0 < φ) :
    slowRollEpsilon Mpl (alphaAttractorPotential lam Mpl n)
      (fun x ↦ 2 * n * lam * Mpl ^ 3 *
        (Real.sqrt 6 * Real.tanh (x / (Real.sqrt 6 * Mpl))) ^ (2 * n - 1) /
        Real.cosh (x / (Real.sqrt 6 * Mpl)) ^ 2) φ =
      4 * (n : ℝ) ^ 2 / (3 * Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2) := by
  rw [slowRollEpsilon_apply, alphaAttractor_logDeriv hn hlam hM hφ]
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsinh2_ne : Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ≠ 0 := by
    refine Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hφ.ne') ?_)
    exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hM.ne'
  rw [div_pow, mul_pow, mul_pow, mul_pow, hs6_sq]
  field_simp [hM.ne', hsinh2_ne]
  ring

/-- Hyperbolic identity `sinh (2 u) ^ 2 = 4 * tanh u ^ 2 / (1 - tanh u ^ 2) ^ 2`. -/
theorem sinh_two_mul_sq_eq_tanh_sq (u : ℝ) :
    Real.sinh (2 * u) ^ 2 = 4 * Real.tanh u ^ 2 / (1 - Real.tanh u ^ 2) ^ 2 := by
  have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have h1 : 1 - Real.tanh u ^ 2 = 1 / Real.cosh u ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (sq_pos_of_pos (Real.cosh_pos u)).ne',
      Real.cosh_sq_sub_sinh_sq]
  rw [Real.sinh_two_mul, h1, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]
  ring

/-- Exact end-of-inflation condition `ε = 1 ↔ sinh (2 φ / (√6 M_pl)) ^ 2 = 4 n ^ 2 / 3`
(repairing the misprinted `2 n ^ 2 / 9` in `main.tex:705`). -/
theorem alphaAttractor_end_sinh_sq_iff {lam Mpl φ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hlam : lam ≠ 0)
    (hM : 0 < Mpl) (hφ : 0 < φ) :
    slowRollEpsilon Mpl (alphaAttractorPotential lam Mpl n)
        (fun x ↦ 2 * n * lam * Mpl ^ 3 *
          (Real.sqrt 6 * Real.tanh (x / (Real.sqrt 6 * Mpl))) ^ (2 * n - 1) /
          Real.cosh (x / (Real.sqrt 6 * Mpl)) ^ 2) φ = 1 ↔
      Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2 = 4 * (n : ℝ) ^ 2 / 3 := by
  rw [alphaAttractor_slowRollEpsilon hn hlam hM hφ]
  have hs_ne : Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ≠ 0 := by
    refine Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hφ.ne') ?_)
    exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hM.ne'
  have hden : 3 * Real.sinh (2 * φ / (Real.sqrt 6 * Mpl)) ^ 2 ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hden]
  constructor <;> intro h <;> linarith

/-- Explicit separation between the exact `4 n ^ 2 / 3` and the misprinted `2 n ^ 2 / 9` in
`main.tex:705`. -/
theorem alphaAttractor_end_sinh_sq_ne_paper {n : ℕ} (hn : 1 ≤ n) :
    4 * (n : ℝ) ^ 2 / 3 ≠ 2 * (n : ℝ) ^ 2 / 9 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro h; linarith [sq_pos_of_pos hn_pos]

/-- Solving `sinh (2 u) ^ 2 = 4 n ^ 2 / 3` for `u > 0` uniquely yields
`tanh u ^ 2 = (3 + 2 n ^ 2 - √(9 + 12 n ^ 2)) / (2 n ^ 2)`. -/
theorem alphaAttractor_end_tanh_sq_eq {u : ℝ} {n : ℕ} (hn : 1 ≤ n) (hu : 0 < u) :
    Real.sinh (2 * u) ^ 2 = 4 * (n : ℝ) ^ 2 / 3 ↔
      Real.tanh u ^ 2 = (3 + 2 * (n : ℝ) ^ 2 - Real.sqrt (9 + 12 * (n : ℝ) ^ 2)) /
        (2 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set t := Real.tanh u ^ 2
  have ht_lt_one : t < 1 := by
    have h1 : Real.tanh u < 1 := Real.tanh_lt_one u
    have h0 : 0 < Real.tanh u := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)
    nlinarith
  rw [sinh_two_mul_sq_eq_tanh_sq u]
  have hquad : 4 * t / (1 - t) ^ 2 = 4 * (n : ℝ) ^ 2 / 3 ↔
      (n : ℝ) ^ 2 * t ^ 2 - (2 * (n : ℝ) ^ 2 + 3) * t + (n : ℝ) ^ 2 = 0 := by
    rw [div_eq_div_iff (sq_pos_of_pos (sub_pos.mpr ht_lt_one)).ne' (by norm_num)]
    constructor <;> intro h <;> linarith
  set disc := Real.sqrt (9 + 12 * (n : ℝ) ^ 2)
  have hdisc_sq : disc ^ 2 = 9 + 12 * (n : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  have hdisc_gt3 : 3 < disc := by
    have hsq : (3 : ℝ) ^ 2 < 9 + 12 * (n : ℝ) ^ 2 := by nlinarith [sq_pos_of_pos hn_pos]
    exact (Real.lt_sqrt (by norm_num)).mpr hsq
  set r₁ := (3 + 2 * (n : ℝ) ^ 2 - disc) / (2 * (n : ℝ) ^ 2)
  set r₂ := (3 + 2 * (n : ℝ) ^ 2 + disc) / (2 * (n : ℝ) ^ 2)
  have hr2_gt1 : 1 < r₂ := by
    dsimp only [r₂]; rw [one_lt_div (by positivity)]; linarith
  have hfac : (n : ℝ) ^ 2 * t ^ 2 - (2 * (n : ℝ) ^ 2 + 3) * t + (n : ℝ) ^ 2 =
      (n : ℝ) ^ 2 * (t - r₁) * (t - r₂) := by
    have hr_sum : r₁ + r₂ = (3 + 2 * (n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      dsimp only [r₁, r₂]; field_simp [hn_pos.ne']; ring
    have hr_prod : r₁ * r₂ = 1 := by
      dsimp only [r₁, r₂]; field_simp [hn_pos.ne']
      nlinarith [hdisc_sq]
    have hquad_exp : (n : ℝ) ^ 2 * (t - r₁) * (t - r₂) =
        (n : ℝ) ^ 2 * t ^ 2 - (n : ℝ) ^ 2 * (r₁ + r₂) * t + (n : ℝ) ^ 2 * (r₁ * r₂) := by ring
    rw [hquad_exp, hr_sum, hr_prod]
    field_simp [hn_pos.ne']
    ring
  rw [hquad, hfac]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | htr1
      · exact absurd h0 (sq_pos_of_pos hn_pos).ne'
      · exact sub_eq_zero.mp htr1
    · exfalso; linarith
  · intro h; rw [h, sub_self, mul_zero, zero_mul]

/-- Exact end-of-inflation potential `V_n(φ_END)` in terms of
`t_n = (3 + 2 n ^ 2 - √(9 + 12 n ^ 2)) / (2 n ^ 2)`. -/
theorem alphaAttractor_potential_end {lam Mpl φ : ℝ} {n : ℕ}
    (ht : Real.tanh (φ / (Real.sqrt 6 * Mpl)) ^ 2 =
      (3 + 2 * (n : ℝ) ^ 2 - Real.sqrt (9 + 12 * (n : ℝ) ^ 2)) / (2 * (n : ℝ) ^ 2)) :
    alphaAttractorPotential lam Mpl n φ =
      lam * Mpl ^ 4 *
        (6 * ((3 + 2 * (n : ℝ) ^ 2 - Real.sqrt (9 + 12 * (n : ℝ) ^ 2)) /
          (2 * (n : ℝ) ^ 2))) ^ n := by
  rw [alphaAttractorPotential_apply, pow_mul, mul_pow,
    Real.sq_sqrt (by norm_num), ht]

/-- Exact end-of-inflation Hubble rate `H_END = √(V_n(φ_END) / (2 M_pl ^ 2))` when
`λ = 6 ^ (-n) * 10 ^ (-10)`. -/
theorem alphaAttractor_hubble_end {Mpl φ H_END : ℝ} {n : ℕ}
    (hM : 0 < Mpl) (hH_nn : 0 ≤ H_END)
    (ht : Real.tanh (φ / (Real.sqrt 6 * Mpl)) ^ 2 =
      (3 + 2 * (n : ℝ) ^ 2 - Real.sqrt (9 + 12 * (n : ℝ) ^ 2)) / (2 * (n : ℝ) ^ 2))
    (hH_sq : H_END ^ 2 = alphaAttractorPotential ((6 : ℝ)⁻¹ ^ n * (10 : ℝ) ^ (-10 : ℝ)) Mpl n φ /
      (2 * Mpl ^ 2)) :
    H_END = Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ)) *
      (((3 + 2 * (n : ℝ) ^ 2 - Real.sqrt (9 + 12 * (n : ℝ) ^ 2)) / (2 * (n : ℝ) ^ 2)) ^
        ((n : ℝ) / 2)) * Mpl := by
  set t_n := (3 + 2 * (n : ℝ) ^ 2 - Real.sqrt (9 + 12 * (n : ℝ) ^ 2)) / (2 * (n : ℝ) ^ 2)
  have ht_nn : 0 ≤ t_n := by rw [← ht]; positivity
  have hV := alphaAttractor_potential_end
    (lam := (6 : ℝ)⁻¹ ^ n * (10 : ℝ) ^ (-10 : ℝ)) (Mpl := Mpl) (φ := φ) (n := n) ht
  have hsix : (6 : ℝ)⁻¹ ^ n * (6 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hH_eq : H_END ^ 2 = (5 * (10 : ℝ) ^ (-11 : ℝ)) * (t_n ^ ((n : ℝ) / 2)) ^ 2 * Mpl ^ 2 := by
    rw [← Real.rpow_natCast (t_n ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul ht_nn,
      show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n by ring, Real.rpow_natCast]
    rw [hH_sq, hV, mul_pow]
    calc (6 : ℝ)⁻¹ ^ n * (10 : ℝ) ^ (-10 : ℝ) * Mpl ^ 4 * (6 ^ n * t_n ^ n) / (2 * Mpl ^ 2)
        = ((6 : ℝ)⁻¹ ^ n * 6 ^ n) * ((10 : ℝ) ^ (-10 : ℝ) / 2) * t_n ^ n *
            (Mpl ^ 4 / Mpl ^ 2) := by ring
      _ = (5 * (10 : ℝ) ^ (-11 : ℝ)) * t_n ^ n * Mpl ^ 2 := by
          rw [hsix, one_mul]; field_simp [hM.ne']; norm_num; ring
  have hsq : H_END ^ 2 =
      (Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ)) * (t_n ^ ((n : ℝ) / 2)) * Mpl) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; exact hH_eq
  rw [← Real.sqrt_sq hH_nn, hsq, Real.sqrt_sq (by positivity)]

/-- `n = 4` `α`-attractor temperature identity
`T_reh^max(4) = pref * (3e-3)^(2/3) * (H_END/M_pl)^(11/6) * M_pl`. -/
theorem alphaAttractor_n4_temp_eq {gReh H_END Mpl : ℝ} (hH : 0 ≤ H_END) (hM : 0 < Mpl) :
    reheatingTempMax gReh (3 * (10 : ℝ) ^ (-3 : ℝ) * (H_END / Mpl) ^ 2) H_END Mpl 4 =
      reheatingTempPrefactor gReh * (3 * (10 : ℝ) ^ (-3 : ℝ)) ^ ((2 : ℝ) / 3) *
        (H_END / Mpl) ^ ((11 : ℝ) / 6) * Mpl := by
  have hratio_nn : 0 ≤ H_END / Mpl := div_nonneg hH hM.le
  rw [reheatingTempMax_apply, show (4 : ℝ) / (2 * (4 - 1)) = 2 / 3 by norm_num,
    Real.mul_rpow (by norm_num) (sq_nonneg _),
    ← Real.rpow_natCast (H_END / Mpl) 2, ← Real.rpow_mul hratio_nn,
    show ((2 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 4 / 3 by norm_num,
    show H_END * Mpl = (H_END / Mpl) * Mpl ^ 2 by field_simp [hM.ne'],
    Real.sqrt_mul hratio_nn, Real.sqrt_sq hM.le, Real.sqrt_eq_rpow]
  calc reheatingTempPrefactor gReh *
        ((3 * (10 : ℝ) ^ (-3 : ℝ)) ^ ((2 : ℝ) / 3) * (H_END / Mpl) ^ ((4 : ℝ) / 3)) *
        ((H_END / Mpl) ^ ((1 : ℝ) / 2) * Mpl)
      = reheatingTempPrefactor gReh * (3 * (10 : ℝ) ^ (-3 : ℝ)) ^ ((2 : ℝ) / 3) *
          ((H_END / Mpl) ^ ((4 : ℝ) / 3) * (H_END / Mpl) ^ ((1 : ℝ) / 2)) * Mpl := by ring
    _ = reheatingTempPrefactor gReh * (3 * (10 : ℝ) ^ (-3 : ℝ)) ^ ((2 : ℝ) / 3) *
          (H_END / Mpl) ^ ((11 : ℝ) / 6) * Mpl := by
        rcases eq_or_lt_of_le hratio_nn with hr0 | hr_pos
        · rw [← hr0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
            Real.zero_rpow (by norm_num), mul_zero]
        · rw [← Real.rpow_add hr_pos, show (4 : ℝ) / 3 + 1 / 2 = 11 / 6 by norm_num]

/-- `n = 8` `α`-attractor temperature identity
`T_reh^max(8) = pref * (6e-4)^(4/7) * (H_END/M_pl)^(23/14) * M_pl`. -/
theorem alphaAttractor_n8_temp_eq {gReh H_END Mpl : ℝ} (hH : 0 ≤ H_END) (hM : 0 < Mpl) :
    reheatingTempMax gReh (6 * (10 : ℝ) ^ (-4 : ℝ) * (H_END / Mpl) ^ 2) H_END Mpl 8 =
      reheatingTempPrefactor gReh * (6 * (10 : ℝ) ^ (-4 : ℝ)) ^ ((4 : ℝ) / 7) *
        (H_END / Mpl) ^ ((23 : ℝ) / 14) * Mpl := by
  have hratio_nn : 0 ≤ H_END / Mpl := div_nonneg hH hM.le
  rw [reheatingTempMax_apply, show (8 : ℝ) / (2 * (8 - 1)) = 4 / 7 by norm_num,
    Real.mul_rpow (by norm_num) (sq_nonneg _),
    ← Real.rpow_natCast (H_END / Mpl) 2, ← Real.rpow_mul hratio_nn,
    show ((2 : ℕ) : ℝ) * ((4 : ℝ) / 7) = 8 / 7 by norm_num,
    show H_END * Mpl = (H_END / Mpl) * Mpl ^ 2 by field_simp [hM.ne'],
    Real.sqrt_mul hratio_nn, Real.sqrt_sq hM.le, Real.sqrt_eq_rpow]
  calc reheatingTempPrefactor gReh *
        ((6 * (10 : ℝ) ^ (-4 : ℝ)) ^ ((4 : ℝ) / 7) * (H_END / Mpl) ^ ((8 : ℝ) / 7)) *
        ((H_END / Mpl) ^ ((1 : ℝ) / 2) * Mpl)
      = reheatingTempPrefactor gReh * (6 * (10 : ℝ) ^ (-4 : ℝ)) ^ ((4 : ℝ) / 7) *
          ((H_END / Mpl) ^ ((8 : ℝ) / 7) * (H_END / Mpl) ^ ((1 : ℝ) / 2)) * Mpl := by ring
    _ = reheatingTempPrefactor gReh * (6 * (10 : ℝ) ^ (-4 : ℝ)) ^ ((4 : ℝ) / 7) *
          (H_END / Mpl) ^ ((23 : ℝ) / 14) * Mpl := by
        rcases eq_or_lt_of_le hratio_nn with hr0 | hr_pos
        · rw [← hr0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num),
            Real.zero_rpow (by norm_num), mul_zero]
        · rw [← Real.rpow_add hr_pos, show (8 : ℝ) / 7 + 1 / 2 = 23 / 14 by norm_num]

/-- Numerical evaluations for `α`-attractors (`n = 4, 8`) at the paper's values
(`H_END = 10⁻⁶, 8 × 10⁻⁷ M_pl`). -/
theorem alphaAttractor_n4_n8_numerical {Mpl : ℝ} (hM : 0 < Mpl) :
    ((10 : ℝ) ^ (-13 : ℝ) * Mpl <
        reheatingTempMax gRehSM (3 * (10 : ℝ) ^ (-3 : ℝ) * ((10 : ℝ) ^ (-6 : ℝ)) ^ 2)
          ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl 4 ∧
      reheatingTempMax gRehSM (3 * (10 : ℝ) ^ (-3 : ℝ) * ((10 : ℝ) ^ (-6 : ℝ)) ^ 2)
          ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl 4 < (1.2 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl) ∧
    ((7 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl <
        reheatingTempMax gRehSM (6 * (10 : ℝ) ^ (-4 : ℝ) * (8 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2)
          (8 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 8 ∧
      reheatingTempMax gRehSM (6 * (10 : ℝ) ^ (-4 : ℝ) * (8 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2)
          (8 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 8 < (8 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl) := by
  have hpre_lo := reheatingTempPrefactor_gRehSM_gt_54
  have hpre_hi := reheatingTempPrefactor_gRehSM_lt_541
  obtain ⟨h4c_lo, h4c_hi⟩ := alpha_c4_bounds
  obtain ⟨h8c_lo, h8c_hi⟩ := alpha_c8_bounds
  have h4_eq : reheatingTempMax gRehSM (3 * (10 : ℝ) ^ (-3 : ℝ) * ((10 : ℝ) ^ (-6 : ℝ)) ^ 2)
      ((10 : ℝ) ^ (-6 : ℝ) * Mpl) Mpl 4 =
      reheatingTempPrefactor gRehSM * (3 * (10 : ℝ) ^ (-3 : ℝ)) ^ ((2 : ℝ) / 3) *
        ((10 : ℝ) ^ (-6 : ℝ)) ^ ((11 : ℝ) / 6) * Mpl := by
    have h := alphaAttractor_n4_temp_eq (gReh := gRehSM) (H_END := (10 : ℝ) ^ (-6 : ℝ) * Mpl)
      (by positivity) hM
    simpa [mul_div_cancel_right₀ _ hM.ne'] using h
  have h4h_lo : (9.999 * (10 : ℝ) ^ (-12 : ℝ)) < ((10 : ℝ) ^ (-6 : ℝ)) ^ ((11 : ℝ) / 6) := by
    rw [show (9.999 * (10 : ℝ) ^ (-12 : ℝ)) = ((9999 : ℕ) : ℝ) / (10 ^ 15 : ℕ) by norm_num,
      show ((10 : ℝ) ^ (-6 : ℝ)) = ((1 : ℕ) : ℝ) / (10 ^ 6 : ℕ) by norm_num]
    exact lt_rpow_div_of_pow_lt (p := 11) (q := 6) (by positivity) (by norm_num)
      (pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num))
  have h4h_hi : ((10 : ℝ) ^ (-6 : ℝ)) ^ ((11 : ℝ) / 6) < (1.001 * (10 : ℝ) ^ (-11 : ℝ)) := by
    rw [show (1.001 * (10 : ℝ) ^ (-11 : ℝ)) = ((1001 : ℕ) : ℝ) / (10 ^ 14 : ℕ) by norm_num,
      show ((10 : ℝ) ^ (-6 : ℝ)) = ((1 : ℕ) : ℝ) / (10 ^ 6 : ℕ) by norm_num]
    exact rpow_div_lt_of_pow_lt (p := 11) (q := 6) (by positivity) (by positivity) (by norm_num)
      (pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num))
  have h8_eq : reheatingTempMax gRehSM (6 * (10 : ℝ) ^ (-4 : ℝ) * (8 * (10 : ℝ) ^ (-7 : ℝ)) ^ 2)
      (8 * (10 : ℝ) ^ (-7 : ℝ) * Mpl) Mpl 8 =
      reheatingTempPrefactor gRehSM * (6 * (10 : ℝ) ^ (-4 : ℝ)) ^ ((4 : ℝ) / 7) *
        (8 * (10 : ℝ) ^ (-7 : ℝ)) ^ ((23 : ℝ) / 14) * Mpl := by
    have h := alphaAttractor_n8_temp_eq (gReh := gRehSM) (H_END := 8 * (10 : ℝ) ^ (-7 : ℝ) * Mpl)
      (by positivity) hM
    simpa [mul_div_cancel_right₀ _ hM.ne'] using h
  have h8h_lo : (9.63 * (10 : ℝ) ^ (-11 : ℝ)) < (8 * (10 : ℝ) ^ (-7 : ℝ)) ^ ((23 : ℝ) / 14) := by
    rw [show (9.63 * (10 : ℝ) ^ (-11 : ℝ)) = ((963 : ℕ) : ℝ) / (10 ^ 13 : ℕ) by norm_num,
      show (8 * (10 : ℝ) ^ (-7 : ℝ)) = ((8 : ℕ) : ℝ) / (10 ^ 7 : ℕ) by norm_num]
    exact lt_rpow_div_of_pow_lt (p := 23) (q := 14) (by positivity) (by norm_num)
      (pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num))
  have h8h_hi : (8 * (10 : ℝ) ^ (-7 : ℝ)) ^ ((23 : ℝ) / 14) < (9.64 * (10 : ℝ) ^ (-11 : ℝ)) := by
    rw [show (9.64 * (10 : ℝ) ^ (-11 : ℝ)) = ((964 : ℕ) : ℝ) / (10 ^ 13 : ℕ) by norm_num,
      show (8 * (10 : ℝ) ^ (-7 : ℝ)) = ((8 : ℕ) : ℝ) / (10 ^ 7 : ℕ) by norm_num]
    exact rpow_div_lt_of_pow_lt (p := 23) (q := 14) (by positivity) (by positivity) (by norm_num)
      (pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [h4_eq]
    calc (10 : ℝ) ^ (-13 : ℝ) * Mpl
        < (0.54 : ℝ) * (2.079 * (10 : ℝ) ^ (-2 : ℝ)) * (9.999 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl := by
          nlinarith
      _ < _ := by gcongr
  · rw [h4_eq]
    calc _ < (0.541 : ℝ) * (2.081 * (10 : ℝ) ^ (-2 : ℝ)) *
          (1.001 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl := by gcongr
      _ < (1.2 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl := by nlinarith
  · rw [h8_eq]
    calc (7 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl
        < (0.54 : ℝ) * (1.441 * (10 : ℝ) ^ (-2 : ℝ)) * (9.63 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl := by
          nlinarith
      _ < _ := by gcongr
  · rw [h8_eq]
    calc _ < (0.541 : ℝ) * (1.443 * (10 : ℝ) ^ (-2 : ℝ)) *
          (9.64 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl := by gcongr
      _ < (8 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl := by nlinarith

/-- Numerical bounds at the repaired end-of-inflation Hubble rates for `n = 4` and `n = 8`
(`H_END ≈ 2.99e-6, 2.98e-6 M_pl`, giving `T_4 ∈ (8e-13, 9e-13) M_pl` and
`T_8 ∈ (6e-12, 7e-12) M_pl`). -/
theorem alphaAttractor_repaired_hubble_bounds {Mpl H4 H8 : ℝ} (hM : 0 < Mpl)
    (hH4 : H4 = Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ)) *
      (((3 + 2 * (4 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (4 : ℝ) ^ 2)) / (2 * (4 : ℝ) ^ 2)) ^
        ((4 : ℝ) / 2)) * Mpl)
    (hH8 : H8 = Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ)) *
      (((3 + 2 * (8 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (8 : ℝ) ^ 2)) / (2 * (8 : ℝ) ^ 2)) ^
        ((8 : ℝ) / 2)) * Mpl) :
    ((2.9 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl < H4 ∧ H4 < (3.1 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl) ∧
    ((8 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl <
        reheatingTempMax gRehSM (3 * (10 : ℝ) ^ (-3 : ℝ) * (H4 / Mpl) ^ 2) H4 Mpl 4 ∧
      reheatingTempMax gRehSM (3 * (10 : ℝ) ^ (-3 : ℝ) * (H4 / Mpl) ^ 2) H4 Mpl 4 <
        (9 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl) ∧
    ((2.9 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl < H8 ∧ H8 < (3.1 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl) ∧
    ((6 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl <
        reheatingTempMax gRehSM (6 * (10 : ℝ) ^ (-4 : ℝ) * (H8 / Mpl) ^ 2) H8 Mpl 8 ∧
      reheatingTempMax gRehSM (6 * (10 : ℝ) ^ (-4 : ℝ) * (H8 / Mpl) ^ 2) H8 Mpl 8 <
        (7 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl) := by
  have hs5_lo : (7.071 * (10 : ℝ) ^ (-6 : ℝ)) < Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ)) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs5_hi : Real.sqrt (5 * (10 : ℝ) ^ (-11 : ℝ)) < (7.072 * (10 : ℝ) ^ (-6 : ℝ)) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hs4_lo : (14.177 : ℝ) < Real.sqrt (9 + 12 * (4 : ℝ) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs4_hi : Real.sqrt (9 + 12 * (4 : ℝ) ^ 2) < (14.178 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have ht4_lo : (0.6506 : ℝ) <
      (3 + 2 * (4 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (4 : ℝ) ^ 2)) / (2 * (4 : ℝ) ^ 2) := by
    linarith only [hs4_hi]
  have ht4_hi : (3 + 2 * (4 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (4 : ℝ) ^ 2)) / (2 * (4 : ℝ) ^ 2) <
      (0.6508 : ℝ) := by
    linarith only [hs4_lo]
  have hH4_lo : (2.99 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl < H4 := by
    rw [hH4, show ((4 : ℝ) / 2) = 2 by norm_num, Real.rpow_two]
    have hp : (0.6506 : ℝ) ^ 2 <
        ((3 + 2 * (4 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (4 : ℝ) ^ 2)) / (2 * (4 : ℝ) ^ 2)) ^ 2 :=
      pow_lt_pow_left₀ ht4_lo (by norm_num) (by norm_num)
    calc (2.99 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl
        < (7.071 * (10 : ℝ) ^ (-6 : ℝ)) * (0.6506 : ℝ) ^ 2 * Mpl := by nlinarith only [hM]
      _ < _ := by gcongr
  have hH4_hi : H4 < (3.00 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl := by
    rw [hH4, show ((4 : ℝ) / 2) = 2 by norm_num, Real.rpow_two]
    have hp : ((3 + 2 * (4 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (4 : ℝ) ^ 2)) /
        (2 * (4 : ℝ) ^ 2)) ^ 2 < (0.6508 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ ht4_hi (by linarith only [ht4_lo]) (by norm_num)
    calc _ < (7.072 * (10 : ℝ) ^ (-6 : ℝ)) * (0.6508 : ℝ) ^ 2 * Mpl := by gcongr
      _ < (3.00 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl := by nlinarith only [hM]
  have hs8_lo : (27.874 : ℝ) < Real.sqrt (9 + 12 * (8 : ℝ) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs8_hi : Real.sqrt (9 + 12 * (8 : ℝ) ^ 2) < (27.875 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have ht8_lo : (0.8056 : ℝ) <
      (3 + 2 * (8 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (8 : ℝ) ^ 2)) / (2 * (8 : ℝ) ^ 2) := by
    linarith only [hs8_hi]
  have ht8_hi : (3 + 2 * (8 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (8 : ℝ) ^ 2)) / (2 * (8 : ℝ) ^ 2) <
      (0.8057 : ℝ) := by
    linarith only [hs8_lo]
  have hH8_lo : (2.97 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl < H8 := by
    rw [hH8, show ((8 : ℝ) / 2) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hp : (0.8056 : ℝ) ^ 4 <
        ((3 + 2 * (8 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (8 : ℝ) ^ 2)) / (2 * (8 : ℝ) ^ 2)) ^ 4 :=
      pow_lt_pow_left₀ ht8_lo (by norm_num) (by norm_num)
    calc (2.97 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl
        < (7.071 * (10 : ℝ) ^ (-6 : ℝ)) * (0.8056 : ℝ) ^ 4 * Mpl := by nlinarith only [hM]
      _ < _ := by gcongr
  have hH8_hi : H8 < (2.99 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl := by
    rw [hH8, show ((8 : ℝ) / 2) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hp : ((3 + 2 * (8 : ℝ) ^ 2 - Real.sqrt (9 + 12 * (8 : ℝ) ^ 2)) /
        (2 * (8 : ℝ) ^ 2)) ^ 4 < (0.8057 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ ht8_hi (by linarith only [ht8_lo]) (by norm_num)
    calc _ < (7.072 * (10 : ℝ) ^ (-6 : ℝ)) * (0.8057 : ℝ) ^ 4 * Mpl := by gcongr
      _ < (2.99 * (10 : ℝ) ^ (-6 : ℝ)) * Mpl := by nlinarith only [hM]
  have hH4_pos : 0 < H4 := lt_trans (by positivity) hH4_lo
  have hH8_pos : 0 < H8 := lt_trans (by positivity) hH8_lo
  have hpre_lo := reheatingTempPrefactor_gRehSM_gt_54
  have hpre_hi := reheatingTempPrefactor_gRehSM_lt_541
  obtain ⟨h4c_lo, h4c_hi⟩ := alpha_c4_bounds
  obtain ⟨h8c_lo, h8c_hi⟩ := alpha_c8_bounds
  have h4h_lo : (7.43 * (10 : ℝ) ^ (-11 : ℝ)) < (H4 / Mpl) ^ ((11 : ℝ) / 6) := by
    have hr : (2.99 * (10 : ℝ) ^ (-6 : ℝ)) < H4 / Mpl := (lt_div_iff₀ hM).mpr hH4_lo
    have hnum : (7.43 * (10 : ℝ) ^ (-11 : ℝ)) < (2.99 * (10 : ℝ) ^ (-6 : ℝ)) ^ ((11 : ℝ) / 6) := by
      rw [show (7.43 * (10 : ℝ) ^ (-11 : ℝ)) = ((743 : ℕ) : ℝ) / (10 ^ 13 : ℕ) by norm_num,
        show (2.99 * (10 : ℝ) ^ (-6 : ℝ)) = ((299 : ℕ) : ℝ) / (10 ^ 8 : ℕ) by norm_num]
      exact lt_rpow_div_of_pow_lt (p := 11) (q := 6) (by positivity) (by norm_num)
        (pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num))
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hr (by norm_num))
  have h4h_hi : (H4 / Mpl) ^ ((11 : ℝ) / 6) < (7.50 * (10 : ℝ) ^ (-11 : ℝ)) := by
    have hr : H4 / Mpl < (3.00 * (10 : ℝ) ^ (-6 : ℝ)) := (div_lt_iff₀ hM).mpr hH4_hi
    have hnum : (3.00 * (10 : ℝ) ^ (-6 : ℝ)) ^ ((11 : ℝ) / 6) < (7.50 * (10 : ℝ) ^ (-11 : ℝ)) := by
      rw [show (3.00 * (10 : ℝ) ^ (-6 : ℝ)) = ((3 : ℕ) : ℝ) / (10 ^ 6 : ℕ) by norm_num,
        show (7.50 * (10 : ℝ) ^ (-11 : ℝ)) = ((75 : ℕ) : ℝ) / (10 ^ 12 : ℕ) by norm_num]
      exact rpow_div_lt_of_pow_lt (p := 11) (q := 6) (by positivity) (by positivity) (by norm_num)
        (pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num))
    exact (Real.rpow_lt_rpow (div_pos hH4_pos hM).le hr (by norm_num)).trans hnum
  have h8h_lo : (8.27 * (10 : ℝ) ^ (-10 : ℝ)) < (H8 / Mpl) ^ ((23 : ℝ) / 14) := by
    have hr : (2.97 * (10 : ℝ) ^ (-6 : ℝ)) < H8 / Mpl := (lt_div_iff₀ hM).mpr hH8_lo
    have hnum : (8.27 * (10 : ℝ) ^ (-10 : ℝ)) < (2.97 * (10 : ℝ) ^ (-6 : ℝ)) ^ ((23 : ℝ) / 14) := by
      rw [show (8.27 * (10 : ℝ) ^ (-10 : ℝ)) = ((827 : ℕ) : ℝ) / (10 ^ 12 : ℕ) by norm_num,
        show (2.97 * (10 : ℝ) ^ (-6 : ℝ)) = ((297 : ℕ) : ℝ) / (10 ^ 8 : ℕ) by norm_num]
      exact lt_rpow_div_of_pow_lt (p := 23) (q := 14) (by positivity) (by norm_num)
        (pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num))
    exact hnum.trans (Real.rpow_lt_rpow (by norm_num) hr (by norm_num))
  have h8h_hi : (H8 / Mpl) ^ ((23 : ℝ) / 14) < (8.41 * (10 : ℝ) ^ (-10 : ℝ)) := by
    have hr : H8 / Mpl < (2.99 * (10 : ℝ) ^ (-6 : ℝ)) := (div_lt_iff₀ hM).mpr hH8_hi
    have hnum : (2.99 * (10 : ℝ) ^ (-6 : ℝ)) ^ ((23 : ℝ) / 14) < (8.41 * (10 : ℝ) ^ (-10 : ℝ)) := by
      rw [show (2.99 * (10 : ℝ) ^ (-6 : ℝ)) = ((299 : ℕ) : ℝ) / (10 ^ 8 : ℕ) by norm_num,
        show (8.41 * (10 : ℝ) ^ (-10 : ℝ)) = ((841 : ℕ) : ℝ) / (10 ^ 12 : ℕ) by norm_num]
      exact rpow_div_lt_of_pow_lt (p := 23) (q := 14) (by positivity) (by positivity) (by norm_num)
        (pow_div_lt_pow_div_of_nat (by norm_num) (by norm_num) (by norm_num))
    exact (Real.rpow_lt_rpow (div_pos hH8_pos hM).le hr (by norm_num)).trans hnum
  refine ⟨⟨lt_trans (mul_lt_mul_of_pos_right (by norm_num) hM) hH4_lo,
      lt_trans hH4_hi (mul_lt_mul_of_pos_right (by norm_num) hM)⟩, ⟨?_, ?_⟩,
    ⟨lt_trans (mul_lt_mul_of_pos_right (by norm_num) hM) hH8_lo,
      lt_trans hH8_hi (mul_lt_mul_of_pos_right (by norm_num) hM)⟩, ⟨?_, ?_⟩⟩
  · rw [alphaAttractor_n4_temp_eq hH4_pos.le hM]
    calc (8 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl
        < (0.54 : ℝ) * (2.079 * (10 : ℝ) ^ (-2 : ℝ)) * (7.43 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl := by
          nlinarith only [hM]
      _ < _ := by gcongr
  · rw [alphaAttractor_n4_temp_eq hH4_pos.le hM]
    calc _ < (0.541 : ℝ) * (2.081 * (10 : ℝ) ^ (-2 : ℝ)) *
          (7.50 * (10 : ℝ) ^ (-11 : ℝ)) * Mpl := by gcongr
      _ < (9 * (10 : ℝ) ^ (-13 : ℝ)) * Mpl := by nlinarith only [hM]
  · rw [alphaAttractor_n8_temp_eq hH8_pos.le hM]
    calc (6 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl
        < (0.54 : ℝ) * (1.441 * (10 : ℝ) ^ (-2 : ℝ)) * (8.27 * (10 : ℝ) ^ (-10 : ℝ)) * Mpl := by
          nlinarith only [hM]
      _ < _ := by gcongr
  · rw [alphaAttractor_n8_temp_eq hH8_pos.le hM]
    calc _ < (0.541 : ℝ) * (1.443 * (10 : ℝ) ^ (-2 : ℝ)) *
          (8.41 * (10 : ℝ) ^ (-10 : ℝ)) * Mpl := by gcongr
      _ < (7 * (10 : ℝ) ^ (-12 : ℝ)) * Mpl := by nlinarith only [hM]

end Papers.arxiv_2411_01671
