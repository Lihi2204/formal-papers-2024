module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2407_08437.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Character Theta Generating Functions and Theorem 1.1

This module formalizes Section 2 (`Lemma \ref{GenFunction}` and its trigonometric counterpart)
and Section 1 (`Theorem \ref{GenFunctionRamanujan}`) of `arXiv:2407.08437`:

1. **General character theta generating functions** over any commutative `ℚ`-algebra `R` and over
   `ℂ`: for any function `χ : ℤ → R` with `χ 1 = 1` and parity `(-1)^a χ(-n) = χ(n)`, the
   exponential generating series of `(-1)^t R_{2t}(χ; q)` equals
   `Θ̃(χ; q)⁻¹ ∑_{n ≥ 1} χ(n) q^{n^2 - 1} n^{a - 1} sin(n Y)` (and over `ℂ`,
   `(2 i Θ(χ; q))⁻¹ ∑_{n ∈ ℤ} χ(n) q^{n^2} n^{a - 1} e^{i n Y}`).
2. **Quadratic character specializations**: specialization of `Θ̃(χ; q)` and `R_{2t}(χ; q)` at
   `χ_{-4}` (`a = 1`, yielding `PowerSeries.jacobiCubeSeries` and
   `PowerSeries.ramanujanUSeries`) and `χ_{12}` (`a = 0`, yielding `pentagonalSeries` and
   `ramanujanV`).
3. **Generating functions for Ramanujan's `U_{2t}(q)` and `V_{2t}(q)`** (`Theorem 1.1`): both
   the `(q; q)_∞^3` / `(q; q)_∞` forms in `(R⟦q⟧)⟦Y⟧` and the expanded `q^{n^2 - 1}` forms.

## Main declarations

- `Papers.arxiv_2407_08437.IsParityBalanced`: parity-balanced character predicate
  `(-1)^a χ(-n) = χ(n)`.
- `Papers.arxiv_2407_08437.genFunction_trig`, `Papers.arxiv_2407_08437.genFunction_complex`:
  trigonometric and complex exponential generating functions for `R_{2t}(χ; q)`.
- `Papers.arxiv_2407_08437.chiNeg4`, `Papers.arxiv_2407_08437.chi12`,
  `Papers.arxiv_2407_08437.signedPentagonalIndex`: Kronecker characters `(-4 / ·)` and
  `(12 / ·)` and the pentagonal index bijection.
- `Papers.arxiv_2407_08437.thetaCharDivX_chiNeg4`,
  `Papers.arxiv_2407_08437.thetaCharDivX_chi12`,
  `Papers.arxiv_2407_08437.generalizedR_chiNeg4`, `Papers.arxiv_2407_08437.generalizedR_chi12`:
  specializations to `PowerSeries.ramanujanUSeries` and `ramanujanV`.
- `Papers.arxiv_2407_08437.uGenSeriesR`, `Papers.arxiv_2407_08437.vGenSeriesR`,
  `Papers.arxiv_2407_08437.genFunctionRamanujan_U`,
  `Papers.arxiv_2407_08437.genFunctionRamanujan_V`: Theorem 1.1 (1) and (2).

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 2
  (`Lemma \ref{GenFunction}`, `Remark`) and Section 1 (`Theorem \ref{GenFunctionRamanujan}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries PaperLib PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

section Section2

variable (R : Type*) [CommRing R]

/-- Parity-adjusted character condition $(-1)^a \chi(-n) = \chi(n)$ for all $n \in \mathbb{Z}$,
corresponding to even $\chi$ when $a = 0$ and odd $\chi$ when $a = 1$. -/
def IsParityBalanced (χ : ℤ → R) (a : ℕ) : Prop :=
  ∀ n : ℤ, (-1 : R) ^ a * χ (-n) = χ n

theorem isParityBalanced_iff (χ : ℤ → R) (a : ℕ) :
    IsParityBalanced R χ a ↔ ∀ n : ℤ, (-1 : R) ^ a * χ (-n) = χ n := Iff.rfl

section GeneratingSeries

variable [Algebra ℚ R]

/-- Bivariate exponential generating series
$\sum_{t \ge 0} (-1)^t R_{2t}(\chi; q) \frac{Y^{2t+1}}{(2t+1)!}$ in `(R⟦q⟧)⟦Y⟧`. -/
noncomputable def genSeriesR {χ : ℤ → R} (hχ1 : χ 1 = 1) (a : ℕ) : PowerSeries (R⟦X⟧) :=
  mk fun m ↦ if Odd m then
    (-1 : R⟦X⟧) ^ (m / 2) * generalizedR R hχ1 a (m / 2) *
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
  else 0

theorem genSeriesR_def {χ : ℤ → R} (hχ1 : χ 1 = 1) (a : ℕ) :
    genSeriesR R hχ1 a = mk fun m ↦ if Odd m then
      (-1 : R⟦X⟧) ^ (m / 2) * generalizedR R hχ1 a (m / 2) *
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
    else 0 := by rw [genSeriesR]

@[simp]
theorem coeff_genSeriesR {χ : ℤ → R} (hχ1 : χ 1 = 1) (a m : ℕ) :
    coeff m (genSeriesR R hχ1 a) = if Odd m then
      (-1 : R⟦X⟧) ^ (m / 2) * generalizedR R hχ1 a (m / 2) *
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
    else 0 := by rw [genSeriesR_def, coeff_mk]

/-- Bivariate trigonometric theta series
$\sum_{n \ge 1} \chi(n) q^{n^2} n^{a-1} \sin(n Y)$ in `(R⟦q⟧)⟦Y⟧`. -/
noncomputable def thetaSinSeries (χ : ℤ → R) (a : ℕ) : PowerSeries (R⟦X⟧) :=
  mk fun m ↦ if Odd m then
    C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
      thetaCharSeries R χ (m + a - 1)
  else 0

theorem thetaSinSeries_def (χ : ℤ → R) (a : ℕ) :
    thetaSinSeries R χ a = mk fun m ↦ if Odd m then
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
        thetaCharSeries R χ (m + a - 1)
    else 0 := by rw [thetaSinSeries]

@[simp]
theorem coeff_thetaSinSeries (χ : ℤ → R) (a m : ℕ) :
    coeff m (thetaSinSeries R χ a) = if Odd m then
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
        thetaCharSeries R χ (m + a - 1)
    else 0 := by rw [thetaSinSeries_def, coeff_mk]

/-- Shifted bivariate trigonometric theta series
$\sum_{n \ge 1} \chi(n) q^{n^2 - 1} n^{a-1} \sin(n Y)$ in `(R⟦q⟧)⟦Y⟧`. -/
noncomputable def thetaSinDivXSeries (χ : ℤ → R) (a : ℕ) : PowerSeries (R⟦X⟧) :=
  mk fun m ↦ if Odd m then
    C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
      thetaCharDivX R χ (m + a - 1)
  else 0

theorem thetaSinDivXSeries_def (χ : ℤ → R) (a : ℕ) :
    thetaSinDivXSeries R χ a = mk fun m ↦ if Odd m then
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
        thetaCharDivX R χ (m + a - 1)
    else 0 := by rw [thetaSinDivXSeries]

@[simp]
theorem coeff_thetaSinDivXSeries (χ : ℤ → R) (a m : ℕ) :
    coeff m (thetaSinDivXSeries R χ a) = if Odd m then
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
        thetaCharDivX R χ (m + a - 1)
    else 0 := by rw [thetaSinDivXSeries_def, coeff_mk]

theorem C_X_mul_thetaSinDivXSeries (χ : ℤ → R) (a : ℕ) :
    C (X : R⟦X⟧) * thetaSinDivXSeries R χ a = thetaSinSeries R χ a := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_C_mul, coeff_thetaSinDivXSeries, coeff_thetaSinSeries]
  split_ifs with hm
  · rw [← mul_assoc, mul_comm (X : R⟦X⟧), mul_assoc, mul_assoc, X_mul_thetaCharDivX, ← mul_assoc]
  · simp

/-- Shifted bivariate cosine theta series
$\sum_{n \ge 1} \chi(n) q^{n^2 - 1} \cos(n Y)$ in `(R⟦q⟧)⟦Y⟧`. -/
noncomputable def thetaCosDivXSeries (χ : ℤ → R) : PowerSeries (R⟦X⟧) :=
  mk fun m ↦ if Even m then
    C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
      thetaCharDivX R χ m
  else 0

theorem thetaCosDivXSeries_def (χ : ℤ → R) :
    thetaCosDivXSeries R χ = mk fun m ↦ if Even m then
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
        thetaCharDivX R χ m
    else 0 := by rw [thetaCosDivXSeries]

@[simp]
theorem coeff_thetaCosDivXSeries (χ : ℤ → R) (m : ℕ) :
    coeff m (thetaCosDivXSeries R χ) = if Even m then
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
        thetaCharDivX R χ m
    else 0 := by rw [thetaCosDivXSeries_def, coeff_mk]

/-- Trigonometric generating function for $R_{2t}(\chi; q)$ (cleared-denominator form):
$\tilde{\Theta}(\chi; q) \sum_{t \ge 0} (-1)^t R_{2t}(\chi; q) \frac{Y^{2t+1}}{(2t+1)!}
= \sum_{n \ge 1} \chi(n) q^{n^2 - 1} n^{a - 1} \sin(n Y)$. -/
theorem genFunction_trig {χ : ℤ → R} (hχ1 : χ 1 = 1) (a : ℕ) :
    C (thetaCharDivX R χ a) * genSeriesR R hχ1 a = thetaSinDivXSeries R χ a := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_C_mul, coeff_genSeriesR, coeff_thetaSinDivXSeries]
  split_ifs with hm
  · obtain ⟨t, rfl⟩ := hm
    rw [show (2 * t + 1) / 2 = t by omega, show 2 * t + 1 + a - 1 = 2 * t + a by omega,
      generalizedR_def]
    calc thetaCharDivX R χ a *
          ((-1 : R⟦X⟧) ^ t *
            (thetaCharDivX R χ (2 * t + a) * ↑(isUnit_thetaCharDivX R hχ1 a).unit⁻¹) *
            C (algebraMap ℚ R (((2 * t + 1).factorial : ℚ)⁻¹)))
        = C (algebraMap ℚ R (((2 * t + 1).factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ t *
            thetaCharDivX R χ (2 * t + a) *
            (thetaCharDivX R χ a * ↑(isUnit_thetaCharDivX R hχ1 a).unit⁻¹) := by ring
      _ = C (algebraMap ℚ R (((2 * t + 1).factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ t *
            thetaCharDivX R χ (2 * t + a) := by
          conv_lhs => arg 2; arg 1; rw [← (isUnit_thetaCharDivX R hχ1 a).unit_spec]
          rw [Units.mul_inv, mul_one]
  · simp

/-- Trigonometric generating function for $R_{2t}(\chi; q)$ (inverted-denominator form):
$\sum_{t \ge 0} (-1)^t R_{2t}(\chi; q) \frac{Y^{2t+1}}{(2t+1)!}
= \tilde{\Theta}(\chi; q)^{-1} \sum_{n \ge 1} \chi(n) q^{n^2 - 1} n^{a - 1} \sin(n Y)$. -/
theorem genFunction_trig_eq_inv_mul {χ : ℤ → R} (hχ1 : χ 1 = 1) (a : ℕ) :
    genSeriesR R hχ1 a =
      C (↑((isUnit_thetaCharDivX R hχ1 a).unit⁻¹) : R⟦X⟧) * thetaSinDivXSeries R χ a := by
  have hinv : (↑((isUnit_thetaCharDivX R hχ1 a).unit⁻¹) : R⟦X⟧) * thetaCharDivX R χ a = 1 := by
    conv_lhs => arg 2; rw [← (isUnit_thetaCharDivX R hχ1 a).unit_spec]
    exact Units.inv_mul _
  rw [← genFunction_trig R hχ1 a, ← mul_assoc, ← map_mul, hinv, map_one, one_mul]

/-- Unshifted trigonometric generating function for $R_{2t}(\chi; q)$:
$\Theta(\chi; q) \sum_{t \ge 0} (-1)^t R_{2t}(\chi; q) \frac{Y^{2t+1}}{(2t+1)!}
= \sum_{n \ge 1} \chi(n) q^{n^2} n^{a - 1} \sin(n Y)$. -/
theorem genFunction_trig_thetaCharSeries {χ : ℤ → R} (hχ1 : χ 1 = 1) (a : ℕ) :
    C (thetaCharSeries R χ a) * genSeriesR R hχ1 a = thetaSinSeries R χ a := by
  rw [← X_mul_thetaCharDivX R χ a, map_mul, mul_assoc, genFunction_trig R hχ1 a,
    C_X_mul_thetaSinDivXSeries]

end GeneratingSeries

section ComplexLemma

/-- Bivariate complex exponential theta series
$\frac{1}{2i} \sum_{n \in \mathbb{Z}} \chi(n) q^{n^2} n^{a-1} e^{inY}$ in `(ℂ⟦q⟧)⟦Y⟧`,
formed by pairing $\pm n$ for $n \ge 1$. -/
noncomputable def thetaExpComplexSeries (χ : ℤ → ℂ) (a : ℕ) : PowerSeries (ℂ⟦X⟧) :=
  mk fun m ↦
    C ((1 / (2 * Complex.I)) * ((m.factorial : ℂ)⁻¹)) *
      mk fun k ↦
        if k = 0 then 0
        else if k.sqrt ^ 2 = k then
          let n : ℕ := k.sqrt
          χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (Complex.I * (n : ℂ)) ^ m +
            χ (-(n : ℤ)) * (-(n : ℤ) : ℂ) ^ ((a : ℤ) - 1) * (-Complex.I * (n : ℂ)) ^ m
        else 0

theorem thetaExpComplexSeries_def (χ : ℤ → ℂ) (a : ℕ) :
    thetaExpComplexSeries χ a = mk fun m ↦
      C ((1 / (2 * Complex.I)) * ((m.factorial : ℂ)⁻¹)) *
        mk fun k ↦
          if k = 0 then 0
          else if k.sqrt ^ 2 = k then
            let n : ℕ := k.sqrt
            χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (Complex.I * (n : ℂ)) ^ m +
              χ (-(n : ℤ)) * (-(n : ℤ) : ℂ) ^ ((a : ℤ) - 1) * (-Complex.I * (n : ℂ)) ^ m
          else 0 := by rw [thetaExpComplexSeries]

@[simp]
theorem coeff_thetaExpComplexSeries (χ : ℤ → ℂ) (a m : ℕ) :
    coeff m (thetaExpComplexSeries χ a) =
      C ((1 / (2 * Complex.I)) * ((m.factorial : ℂ)⁻¹)) *
        mk fun k ↦
          if k = 0 then 0
          else if k.sqrt ^ 2 = k then
            let n : ℕ := k.sqrt
            χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (Complex.I * (n : ℂ)) ^ m +
              χ (-(n : ℤ)) * (-(n : ℤ) : ℂ) ^ ((a : ℤ) - 1) * (-Complex.I * (n : ℂ)) ^ m
          else 0 := by rw [thetaExpComplexSeries_def, coeff_mk]

private lemma complex_pair_term_eq {χ : ℤ → ℂ} {a : ℕ} (hpar : IsParityBalanced ℂ χ a)
    {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    (1 / (2 * Complex.I)) *
        (χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (Complex.I * (n : ℂ)) ^ m +
          χ (-(n : ℤ)) * (-(n : ℤ) : ℂ) ^ ((a : ℤ) - 1) * (-Complex.I * (n : ℂ)) ^ m) =
      if Odd m then (-1 : ℂ) ^ (m / 2) * (χ (n : ℤ) * (n : ℂ) ^ (m + a - 1)) else 0 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hneg_zpow : (-(n : ℤ) : ℂ) ^ ((a : ℤ) - 1) =
      (-1 : ℂ) ^ ((a : ℤ) - 1) * (n : ℂ) ^ ((a : ℤ) - 1) := by
    rw [show (-(n : ℤ) : ℂ) = -(n : ℂ) by push_cast; ring, neg_eq_neg_one_mul, mul_zpow]
  have hsign : χ (-(n : ℤ)) * (-1 : ℂ) ^ ((a : ℤ) - 1) = -χ (n : ℤ) := by
    have hexp : (-1 : ℂ) ^ (a : ℤ) * (-1 : ℂ) ^ ((a : ℤ) - 1) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        show (a : ℤ) + ((a : ℤ) - 1) = 2 * (a : ℤ) - 1 by ring,
        zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
      norm_num
    have hsq1 : (-1 : ℂ) ^ a * (-1 : ℂ) ^ (a : ℤ) = 1 := by
      rw [zpow_natCast, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc χ (-(n : ℤ)) * (-1 : ℂ) ^ ((a : ℤ) - 1)
        = (χ (-(n : ℤ)) * (-1 : ℂ) ^ ((a : ℤ) - 1)) *
            ((-1 : ℂ) ^ a * (-1 : ℂ) ^ (a : ℤ)) := by rw [hsq1, mul_one]
      _ = ((-1 : ℂ) ^ a * χ (-(n : ℤ))) * ((-1 : ℂ) ^ (a : ℤ) * (-1 : ℂ) ^ ((a : ℤ) - 1)) := by
          ring
      _ = -χ (n : ℤ) := by rw [hpar (n : ℤ), hexp]; ring
  have hpair :
      χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (Complex.I * (n : ℂ)) ^ m +
        χ (-(n : ℤ)) * (-(n : ℤ) : ℂ) ^ ((a : ℤ) - 1) * (-Complex.I * (n : ℂ)) ^ m =
      χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (n : ℂ) ^ m *
        (Complex.I ^ m - (-Complex.I) ^ m) := by
    rw [hneg_zpow, mul_pow, mul_pow]
    calc χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (Complex.I ^ m * (n : ℂ) ^ m) +
          χ (-(n : ℤ)) * ((-1 : ℂ) ^ ((a : ℤ) - 1) * (n : ℂ) ^ ((a : ℤ) - 1)) *
            ((-Complex.I) ^ m * (n : ℂ) ^ m)
        = χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (n : ℂ) ^ m * Complex.I ^ m +
            (χ (-(n : ℤ)) * (-1 : ℂ) ^ ((a : ℤ) - 1)) * (n : ℂ) ^ ((a : ℤ) - 1) * (n : ℂ) ^ m *
              (-Complex.I) ^ m := by ring
      _ = _ := by rw [hsign]; ring
  rw [hpair]
  rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
  · have hev : ¬ Odd (2 * t) := Nat.not_odd_iff_even.mpr (even_two_mul t)
    have hI : Complex.I ^ (2 * t) - (-Complex.I) ^ (2 * t) = 0 := by
      rw [pow_mul, pow_mul, neg_sq, sub_self]
    simp only [hev, ↓reduceIte, hI, mul_zero]
  · have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
    simp only [hodd, ↓reduceIte]
    have hI : Complex.I ^ (2 * t + 1) - (-Complex.I) ^ (2 * t + 1) =
        2 * Complex.I * (-1 : ℂ) ^ t := by
      rw [pow_succ, pow_succ, pow_mul, pow_mul, Complex.I_sq, neg_sq, Complex.I_sq]; ring
    have hpow : (n : ℂ) ^ ((a : ℤ) - 1) * (n : ℂ) ^ (2 * t + 1) =
        (n : ℂ) ^ (2 * t + 1 + a - 1) := by
      rw [← zpow_natCast (n : ℂ) (2 * t + 1), ← zpow_add₀ hnC, ← zpow_natCast]
      congr 1; omega
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    rw [show (2 * t + 1) / 2 = t by omega, hI]
    calc 1 / (2 * Complex.I) *
          (χ (n : ℤ) * (n : ℂ) ^ ((a : ℤ) - 1) * (n : ℂ) ^ (2 * t + 1) *
            (2 * Complex.I * (-1 : ℂ) ^ t))
        = (-1 : ℂ) ^ t * (χ (n : ℤ) * ((n : ℂ) ^ ((a : ℤ) - 1) * (n : ℂ) ^ (2 * t + 1))) *
            ((2 * Complex.I) / (2 * Complex.I)) := by ring
      _ = (-1 : ℂ) ^ t * (χ (n : ℤ) * (n : ℂ) ^ (2 * t + 1 + a - 1)) := by
            rw [hpow, div_self h2I, mul_one]

theorem thetaExpComplexSeries_eq_thetaSinSeries {χ : ℤ → ℂ} {a : ℕ}
    (hpar : IsParityBalanced ℂ χ a) :
    thetaExpComplexSeries χ a = thetaSinSeries ℂ χ a := by
  refine PowerSeries.ext fun m ↦ PowerSeries.ext fun k ↦ ?_
  rw [coeff_thetaExpComplexSeries, coeff_thetaSinSeries, coeff_C_mul, coeff_mk]
  by_cases hk0 : k = 0
  · subst hk0; by_cases hm : Odd m <;> simp [hm]
  · simp only [hk0, ↓reduceIte]
    by_cases hsq : k.sqrt ^ 2 = k
    · simp only [hsq, ↓reduceIte]
      have hsq_ne : k.sqrt ≠ 0 := fun h ↦ hk0 (by rw [← hsq, h]; norm_num)
      have hp := complex_pair_term_eq hpar hsq_ne m
      by_cases hm : Odd m
      · simp only [hm, ↓reduceIte] at hp ⊢
        have hpow : ((-1 : ℂ⟦X⟧) ^ (m / 2)) = C ((-1 : ℂ) ^ (m / 2)) := by
          rw [← map_one C, ← map_neg, ← map_pow]
        rw [hpow, ← map_mul, coeff_C_mul, thetaCharSeries_def, coeff_mk]
        simp only [hk0, hsq, ↓reduceIte, map_inv₀, map_natCast]
        rw [mul_assoc _ ((m.factorial : ℂ)⁻¹), mul_comm ((m.factorial : ℂ)⁻¹), ← mul_assoc, hp]
        ring
      · simp only [hm, ↓reduceIte] at hp ⊢
        rw [mul_assoc _ ((m.factorial : ℂ)⁻¹), mul_comm ((m.factorial : ℂ)⁻¹), ← mul_assoc, hp,
          zero_mul, map_zero]
    · simp only [hsq, ↓reduceIte, mul_zero]
      by_cases hm : Odd m
      · simp only [hm, ↓reduceIte]
        have hpow : ((-1 : ℂ⟦X⟧) ^ (m / 2)) = C ((-1 : ℂ) ^ (m / 2)) := by
          rw [← map_one C, ← map_neg, ← map_pow]
        rw [hpow, ← map_mul, coeff_C_mul, thetaCharSeries_def, coeff_mk]
        simp [hk0, hsq]
      · simp only [hm, ↓reduceIte, map_zero]

/-- Complex exponential generating function for $R_{2t}(\chi; q)$ (`Lemma \ref{GenFunction}`):
$\Theta(\chi; q) \sum_{t \ge 0} (-1)^t R_{2t}(\chi; q) \frac{Y^{2t+1}}{(2t+1)!}
= \frac{1}{2i} \sum_{n \in \mathbb{Z}} \chi(n) q^{n^2} n^{a - 1} e^{i n Y}$. -/
theorem genFunction_complex {χ : ℤ → ℂ} (hχ1 : χ 1 = 1) {a : ℕ}
    (hpar : IsParityBalanced ℂ χ a) :
    C (thetaCharSeries ℂ χ a) * genSeriesR ℂ hχ1 a = thetaExpComplexSeries χ a := by
  rw [thetaExpComplexSeries_eq_thetaSinSeries hpar]
  exact genFunction_trig_thetaCharSeries ℂ hχ1 a

end ComplexLemma

end Section2

section QuadraticCharacters

variable (R : Type*) [Ring R]

/-- Quadratic Kronecker character $\chi_{-4}(n) = \left(\frac{-4}{n}\right)$ valued in `R`. -/
def chiNeg4 (n : ℤ) : R := (TauCeti.kroneckerSym (-4) n : R)

theorem chiNeg4_def (n : ℤ) : chiNeg4 R n = (TauCeti.kroneckerSym (-4) n : R) := by rw [chiNeg4]

@[simp] theorem chiNeg4_zero : chiNeg4 R 0 = 0 := by
  rw [chiNeg4_def, TauCeti.kroneckerSym_zero_right]; simp

@[simp] theorem chiNeg4_one : chiNeg4 R 1 = 1 := by
  rw [chiNeg4_def, TauCeti.kroneckerSym_one_right]; simp

@[simp] theorem chiNeg4_neg (n : ℤ) : chiNeg4 R (-n) = -chiNeg4 R n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [chiNeg4_def, chiNeg4_def, show -n = (-1 : ℤ) * n by ring,
      TauCeti.kroneckerSym_mul_right (-4) (by norm_num) hn, TauCeti.kroneckerSym_neg_one_right]
    simp

theorem isParityBalanced_chiNeg4 {S : Type*} [CommRing S] :
    IsParityBalanced S (chiNeg4 S) 1 := fun n ↦ by simp

theorem chiNeg4_even {n : ℤ} (hn : Even n) : chiNeg4 R n = 0 := by
  rw [chiNeg4_def]
  have h0 : TauCeti.kroneckerSym (-4) n = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; intro hg; obtain ⟨m, rfl⟩ := hn
    have h2 : (2 : ℕ) ∣ (-4 : ℤ).gcd (m + m) :=
      Int.dvd_gcd (by decide : (2 : ℤ) ∣ -4) ⟨m, by ring⟩
    rw [hg] at h2; omega
  rw [h0, Int.cast_zero]

theorem chiNeg4_two_mul_add_one (k : ℕ) : chiNeg4 R (2 * k + 1) = (-1 : R) ^ k := by
  rw [chiNeg4_def]
  have hk : TauCeti.kroneckerSym (-4) (2 * (k : ℤ) + 1) = (-1 : ℤ) ^ k := by
    rw [TauCeti.kroneckerSym_mod_right (D := -4) (Or.inl (by decide))]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [show (2 * ((2 * m : ℕ) : ℤ) + 1) % (-4 : ℤ) = 1 by rw [Int.emod_neg]; omega,
        TauCeti.kroneckerSym_one_right, pow_mul, neg_one_sq, one_pow]
    · rw [show (2 * ((2 * m + 1 : ℕ) : ℤ) + 1) % (-4 : ℤ) = (3 : ℕ) by rw [Int.emod_neg]; omega,
        TauCeti.kroneckerSym_eq_jacobiSym (-4) (by decide),
        pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
        ← jacobiSym.div_four_left (a := -4) (by decide) (by decide),
        show (-4 : ℤ) / 4 = -1 by decide, jacobiSym.at_neg_one (by decide)]
      decide
  rw [hk, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem odd_sq_sub_one_eq_eight_mul_tri (k : ℕ) :
    (2 * k + 1) ^ 2 - 1 = 8 * (k * (k + 1) / 2) := by
  have ht : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  have h1 : 1 ≤ (2 * k + 1) ^ 2 := by nlinarith
  zify [h1]; linarith

/-- Quadratic Kronecker character $\chi_{12}(n) = \left(\frac{12}{n}\right)$ valued in `R`. -/
def chi12 (n : ℤ) : R := (TauCeti.kroneckerSym 12 n : R)

theorem chi12_def (n : ℤ) : chi12 R n = (TauCeti.kroneckerSym 12 n : R) := by rw [chi12]

@[simp] theorem chi12_zero : chi12 R 0 = 0 := by
  rw [chi12_def, TauCeti.kroneckerSym_zero_right]; simp

@[simp] theorem chi12_one : chi12 R 1 = 1 := by
  rw [chi12_def, TauCeti.kroneckerSym_one_right]; simp

@[simp] theorem chi12_neg (n : ℤ) : chi12 R (-n) = chi12 R n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [chi12_def, chi12_def, show -n = (-1 : ℤ) * n by ring,
      TauCeti.kroneckerSym_mul_right 12 (by norm_num) hn, TauCeti.kroneckerSym_neg_one_right]
    simp

theorem isParityBalanced_chi12 {S : Type*} [CommRing S] :
    IsParityBalanced S (chi12 S) 0 := fun n ↦ by simp

theorem chi12_eq_zero_of_not_coprime {n : ℕ} (h : ¬ n.Coprime 12) : chi12 R n = 0 := by
  rw [chi12_def]
  have h0 : TauCeti.kroneckerSym 12 n = 0 := by
    rw [TauCeti.kroneckerSym_eq_zero_iff]; intro hg; apply h; rw [Nat.Coprime]
    exact Nat.gcd_comm 12 n ▸ (Int.gcd_natCast_natCast 12 n ▸ hg)
  rw [h0, Int.cast_zero]

/-- Signed pentagonal index $j \in \mathbb{Z}$ associated to $n \in \mathbb{N}$ with
$\gcd(n, 12) = 1$, satisfying $|6j - 1| = n$, $n^2 - 1 = 24 \cdot \mathrm{pentagonal}(j)$,
and $\chi_{12}(n) = (-1)^j$. -/
def signedPentagonalIndex (n : ℕ) : ℤ :=
  if n % 6 = 1 then -((n / 6 : ℕ) : ℤ) else ((n / 6 + 1 : ℕ) : ℤ)

theorem signedPentagonalIndex_def (n : ℕ) :
    signedPentagonalIndex n =
      if n % 6 = 1 then -((n / 6 : ℕ) : ℤ) else ((n / 6 + 1 : ℕ) : ℤ) := by
  rw [signedPentagonalIndex]

private lemma coprime_twelve_mod_six {n : ℕ} (h : n.Coprime 12) : n % 6 = 1 ∨ n % 6 = 5 := by
  have h2 : ¬ (2 ∣ n) := fun hd ↦ by
    have := Nat.dvd_gcd hd (by decide : 2 ∣ 12); rw [h.gcd_eq_one] at this; omega
  have h3 : ¬ (3 ∣ n) := fun hd ↦ by
    have := Nat.dvd_gcd hd (by decide : 3 ∣ 12); rw [h.gcd_eq_one] at this; omega
  omega

theorem signedPentagonalIndex_six_mul_sub_one (j : ℤ) :
    signedPentagonalIndex (6 * j - 1).natAbs = j := by
  rw [signedPentagonalIndex_def]
  cases j with
  | ofNat k =>
    rcases k with _ | k
    · decide
    · simp only [Int.ofNat_eq_natCast]
      have habs : (6 * ((k + 1 : ℕ) : ℤ) - 1).natAbs = 6 * k + 5 := by omega
      rw [habs, ite_eq_right (by omega), show (6 * k + 5) / 6 = k by omega]
  | negSucc k =>
    have habs : (6 * (Int.negSucc k) - 1).natAbs = 6 * (k + 1) + 1 := by omega
    rw [habs]
    simp [show (6 * (k + 1) + 1) % 6 = 1 by omega, show (6 * (k + 1) + 1) / 6 = k + 1 by omega,
      Int.negSucc_eq]

theorem six_mul_signedPentagonalIndex_sub_one_natAbs {n : ℕ} (h : n.Coprime 12) :
    (6 * signedPentagonalIndex n - 1).natAbs = n := by
  rw [signedPentagonalIndex_def]
  rcases coprime_twelve_mod_six h with h1 | h5
  · simp only [h1, ↓reduceIte]; omega
  · simp only [show n % 6 ≠ 1 by omega, ↓reduceIte]; omega

theorem sq_sub_one_eq_twentyfour_mul_pentagonal {n : ℕ} (h : n.Coprime 12) :
    n ^ 2 - 1 = 24 * pentagonal (signedPentagonalIndex n) := by
  have h24 : (24 : ℤ) * (pentagonal (signedPentagonalIndex n) : ℤ) =
      12 * (signedPentagonalIndex n * (3 * signedPentagonalIndex n - 1)) := by
    have hp := two_mul_natCast_pentagonal (signedPentagonalIndex n); linarith
  have hsq : ((n : ℤ)) ^ 2 = (6 * signedPentagonalIndex n - 1) ^ 2 := by
    conv_lhs => rw [← six_mul_signedPentagonalIndex_sub_one_natAbs h, Int.natAbs_sq]
  have hring : (6 * signedPentagonalIndex n - 1) ^ 2 - 1 =
      12 * (signedPentagonalIndex n * (3 * signedPentagonalIndex n - 1)) := by ring
  have hpos : 1 ≤ n ^ 2 := by
    rcases n with _ | n
    · simp at h
    · exact Nat.one_le_pow 2 _ (Nat.succ_pos n)
  zify [hpos]; linarith

theorem chi12_eq_negOnePow_signedPentagonalIndex {n : ℕ} (h : n.Coprime 12) :
    chi12 R n = (Int.negOnePow (signedPentagonalIndex n) : R) := by
  rw [chi12_def]
  suffices hZ : TauCeti.kroneckerSym 12 n = Int.negOnePow (signedPentagonalIndex n) from
    congrArg Int.cast hZ
  rw [TauCeti.kroneckerSym_mod_right (D := 12) (Or.inl (by decide)), signedPentagonalIndex_def]
  rcases coprime_twelve_mod_six h with h1 | h5
  · simp only [h1, ↓reduceIte, Int.negOnePow_neg]
    set k : ℕ := n / 6
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · rw [show (n : ℤ) % 12 = 1 by omega, hm, TauCeti.kroneckerSym_one_right]; simp
    · rw [show (n : ℤ) % 12 = (7 : ℕ) by omega, hm,
        TauCeti.kroneckerSym_eq_jacobiSym 12 (by decide),
        show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by push_cast; ring,
        Int.negOnePow_two_mul_add_one,
        ← jacobiSym.div_four_left (a := 12) (by decide) (by decide),
        show (12 : ℤ) / 4 = ((3 : ℕ) : ℤ) by rfl,
        jacobiSym.quadratic_reciprocity (by decide) (by decide),
        jacobiSym.mod_left, show ((7 : ℕ) : ℤ) % (3 : ℕ) = 1 by decide,
        jacobiSym.one_left]
      decide
  · simp only [show n % 6 ≠ 1 by omega, ↓reduceIte]
    set k : ℕ := n / 6
    rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
    · rw [show (n : ℤ) % 12 = (5 : ℕ) by omega, hm,
        TauCeti.kroneckerSym_eq_jacobiSym 12 (by decide),
        show ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 by push_cast; ring,
        Int.negOnePow_two_mul_add_one,
        ← jacobiSym.div_four_left (a := 12) (by decide) (by decide),
        show (12 : ℤ) / 4 = ((3 : ℕ) : ℤ) by rfl,
        ← jacobiSym.quadratic_reciprocity_one_mod_four (by decide) (by decide),
        jacobiSym.mod_left, show ((5 : ℕ) : ℤ) % (3 : ℕ) = 2 by decide,
        jacobiSym.at_two (by decide)]
      decide
    · rw [show (n : ℤ) % 12 = (11 : ℕ) by omega, hm,
        TauCeti.kroneckerSym_eq_jacobiSym 12 (by decide),
        show ((2 * m + 1 + 1 : ℕ) : ℤ) = 2 * ((m : ℤ) + 1) by push_cast; ring,
        Int.negOnePow_two_mul,
        ← jacobiSym.div_four_left (a := 12) (by decide) (by decide),
        show (12 : ℤ) / 4 = ((3 : ℕ) : ℤ) by rfl,
        jacobiSym.quadratic_reciprocity (by decide) (by decide),
        jacobiSym.mod_left, show ((11 : ℕ) : ℤ) % (3 : ℕ) = 2 by decide,
        jacobiSym.at_two (by decide)]
      decide

end QuadraticCharacters

section SpecializationsAndJacobi

variable (R : Type*) [CommRing R]

private lemma abs_le_pentagonal (j : ℤ) : j.natAbs ≤ pentagonal j := by
  have hp := two_mul_natCast_pentagonal j
  cases j with
  | ofNat k =>
    rcases k with _ | k
    · simp
    · rw [Int.ofNat_eq_natCast, Int.natAbs_natCast]
      rw [Int.ofNat_eq_natCast] at hp
      have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      zify at hp ⊢
      nlinarith
  | negSucc k =>
    rw [Int.natAbs_negSucc]
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    zify
    rw [Int.negSucc_eq] at hp ⊢
    nlinarith

theorem thetaCharDivX_chiNeg4_odd (t : ℕ) :
    thetaCharDivX R (chiNeg4 R) (2 * t + 1) =
      PowerSeries.expand 8 (by decide) (jacobiOddMomentSeries R t) := by
  ext k
  rw [thetaCharDivX_def, thetaCharSeries_def, coeff_mk, coeff_mk]
  by_cases hd : 8 ∣ k
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_expand_mul]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hsq : (8 * m + 1).sqrt ^ 2 = 8 * m + 1
    · simp only [hsq, ↓reduceIte]
      set n : ℕ := (8 * m + 1).sqrt
      have hn_odd : Odd n := by
        rw [← Nat.not_even_iff_odd]; rintro ⟨c, hc⟩; rw [hc] at hsq
        have hring : (c + c) ^ 2 = 4 * (c * c) := by ring
        omega
      obtain ⟨r, hr⟩ := hn_odd
      have hm_eq : r * (r + 1) / 2 = m := by
        have h8 := odd_sq_sub_one_eq_eight_mul_tri r
        have hsq' : (2 * r + 1) ^ 2 = 8 * m + 1 := by rw [← hr]; exact hsq
        have hpos : 1 ≤ (2 * r + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        omega
      rw [← hm_eq, coeff_jacobiOddMomentSeries_tri]
      simp only [hr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        chiNeg4_two_mul_add_one]
    · simp only [hsq, ↓reduceIte]
      symm
      refine coeff_jacobiOddMomentSeries_eq_zero R t fun s hs ↦ hsq ?_
      have h8 := odd_sq_sub_one_eq_eight_mul_tri s
      have hpos : 1 ≤ (2 * s + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      have hsq' : (2 * s + 1) ^ 2 = 8 * m + 1 := by omega
      simp [← hsq']
  · rw [coeff_expand_of_not_dvd 8 (by decide) _ hd]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs with hsq
    · rcases Nat.even_or_odd' (k + 1).sqrt with ⟨r, hr | hr⟩
      · rw [chiNeg4_even R ⟨r, by omega⟩, zero_mul]
      · exfalso; apply hd
        have h8 := odd_sq_sub_one_eq_eight_mul_tri r
        have hsq' : (2 * r + 1) ^ 2 = k + 1 := by rw [← hr]; exact hsq
        have hpos : 1 ≤ (2 * r + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
        exact ⟨r * (r + 1) / 2, by omega⟩
    · rfl

theorem thetaCharDivX_chiNeg4 :
    thetaCharDivX R (chiNeg4 R) 1 =
      PowerSeries.expand 8 (by decide) (jacobiCubeSeries R) := by
  simpa [jacobiOddMomentSeries_zero] using thetaCharDivX_chiNeg4_odd R 0

theorem thetaCharDivX_chi12_even (t : ℕ) :
    thetaCharDivX R (chi12 R) (2 * t) =
      PowerSeries.expand 24 (by decide) (ramanujanVNum R t) := by
  ext k
  rw [thetaCharDivX_def, thetaCharSeries_def, coeff_mk, coeff_mk]
  by_cases hd : 24 ∣ k
  · obtain ⟨m, rfl⟩ := hd
    rw [coeff_expand_mul, ramanujanVNum_def, coeff_mk]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    by_cases hsq : (24 * m + 1).sqrt ^ 2 = 24 * m + 1
    · simp only [hsq, ↓reduceIte]
      set n : ℕ := (24 * m + 1).sqrt
      have hcop : n.Coprime 12 := by
        have h2 : ¬ 2 ∣ n := by
          rintro ⟨c, hc⟩; rw [hc] at hsq
          have hring : (2 * c) ^ 2 = 4 * (c * c) := by ring
          omega
        have h3 : ¬ 3 ∣ n := by
          rintro ⟨c, hc⟩; rw [hc] at hsq
          have hring : (3 * c) ^ 2 = 3 * (3 * c * c) := by ring
          omega
        rw [show (12 : ℕ) = 3 * 2 ^ 2 by decide]
        exact Nat.Coprime.mul_right
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr h3).symm
          (Nat.Coprime.pow_right 2 (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2).symm)
      set j₀ : ℤ := signedPentagonalIndex n
      have hp_eq : pentagonal j₀ = m := by
        have h24 := sq_sub_one_eq_twentyfour_mul_pentagonal hcop; dsimp only [j₀]; omega
      rw [Finset.sum_eq_single (-j₀)]
      · simp only [neg_neg, hp_eq, ↓reduceIte, Int.negOnePow_neg]
        rw [chi12_eq_negOnePow_signedPentagonalIndex R hcop]
        have habs := six_mul_signedPentagonalIndex_sub_one_natAbs hcop
        have hpow_neg : ((6 * (-j₀) + 1 : ℤ) : R) ^ (2 * t) =
            ((6 * j₀ - 1 : ℤ) : R) ^ (2 * t) := by
          rw [show (6 * (-j₀) + 1 : ℤ) = -(6 * j₀ - 1) by ring, Int.cast_neg, pow_mul, neg_sq,
            ← pow_mul]
        have hnat : (((6 * j₀ - 1).natAbs : ℕ) : R) ^ (2 * t) =
            ((6 * j₀ - 1 : ℤ) : R) ^ (2 * t) := by
          rcases Int.natAbs_eq (6 * j₀ - 1) with hpos | hneg'
          · conv_rhs => rw [hpos]
            simp
          · conv_rhs => rw [hneg']
            rw [Int.cast_neg, Int.cast_natCast, pow_mul, pow_mul, neg_sq]
        rw [hpow_neg, ← hnat, habs]
      · intro s _ hs
        split_ifs with hps
        · exfalso; apply hs; have hinj := pentagonal_injective (hps.trans hp_eq.symm); omega
        · rfl
      · intro hnot
        have hj₀_mem : -j₀ ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
          rw [Finset.mem_Icc]; have habs := hp_eq ▸ abs_le_pentagonal j₀; omega
        exact False.elim (hnot hj₀_mem)
    · simp only [hsq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      split_ifs with hps
      · exfalso; apply hsq
        set n : ℕ := (6 * (-s) - 1).natAbs
        have h24 : 24 * pentagonal (-s) = n ^ 2 - 1 := by
          have h24' : (24 : ℤ) * (pentagonal (-s) : ℤ) = 12 * ((-s) * (3 * (-s) - 1)) := by
            have hp := two_mul_natCast_pentagonal (-s); linarith
          have hsq' : ((n : ℤ)) ^ 2 = (6 * (-s) - 1) ^ 2 := Int.natAbs_sq _
          have hring : (6 * (-s) - 1) ^ 2 - 1 = 12 * ((-s) * (3 * (-s) - 1)) := by ring
          have hpos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (Int.natAbs_pos.mpr (by omega))
          zify [hpos]; linarith
        have hpos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (Int.natAbs_pos.mpr (by omega))
        have hsq' : n ^ 2 = 24 * m + 1 := by omega
        simp [← hsq']
      · rfl
  · rw [coeff_expand_of_not_dvd 24 (by decide) _ hd]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    split_ifs with hsq
    · by_cases hcop : (k + 1).sqrt.Coprime 12
      · exfalso; apply hd
        have h24 := sq_sub_one_eq_twentyfour_mul_pentagonal hcop
        exact ⟨pentagonal (signedPentagonalIndex (k + 1).sqrt), by omega⟩
      · rw [chi12_eq_zero_of_not_coprime R hcop, zero_mul]
    · rfl

theorem thetaCharDivX_chi12 :
    thetaCharDivX R (chi12 R) 0 =
      PowerSeries.expand 24 (by decide) (pentagonalSeries R) := by
  have hv0 : ramanujanVNum R 0 = pentagonalSeries R := by
    ext m
    rw [ramanujanVNum_def, coeff_mk]
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨j, rfl⟩ := hm
      rw [coeff_pentagonalSeries_pentagonal, Finset.sum_eq_single (-j)]
      · simp
      · intro s _ hs
        split_ifs with hps
        · exfalso; apply hs; have := pentagonal_injective hps; omega
        · rfl
      · intro hnot
        have hj_mem : -j ∈ Finset.Icc (-(pentagonal j : ℤ)) (pentagonal j : ℤ) := by
          rw [Finset.mem_Icc]; have := abs_le_pentagonal j; omega
        exact False.elim (hnot hj_mem)
    · rw [coeff_pentagonalSeries_eq_zero R hm]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      split_ifs with hps
      · exact False.elim (hm ⟨-s, hps⟩)
      · rfl
  simpa [hv0] using thetaCharDivX_chi12_even R 0

theorem generalizedR_chiNeg4 (t : ℕ) :
    generalizedR R (chiNeg4_one R) 1 t =
      PowerSeries.expand 8 (by decide) (ramanujanUSeries R t) := by
  refine (isUnit_thetaCharDivX R (chiNeg4_one R) 1).mul_left_cancel ?_
  have hL : thetaCharDivX R (chiNeg4 R) 1 * generalizedR R (chiNeg4_one R) 1 t =
      thetaCharDivX R (chiNeg4 R) (2 * t + 1) := by
    rw [generalizedR_def, mul_left_comm]
    conv_lhs => arg 2; arg 1; rw [← (isUnit_thetaCharDivX R (chiNeg4_one R) 1).unit_spec]
    rw [Units.mul_inv, mul_one]
  rw [hL, thetaCharDivX_chiNeg4, ← map_mul, jacobiCubeSeries_mul_ramanujanUSeries,
    thetaCharDivX_chiNeg4_odd]

theorem generalizedR_chi12 (t : ℕ) :
    generalizedR R (chi12_one R) 0 t =
      PowerSeries.expand 24 (by decide) (ramanujanV R t) := by
  have h1 := (isUnit_thetaCharDivX R (chi12_one R) 0).unit_spec
  have hmul : thetaCharDivX R (chi12 R) 0 *
      expand 24 (by decide) (↑(isUnit_pentagonalSeries (R := R)).unit⁻¹ : R⟦X⟧) = 1 := by
    have hmul0 : (expand 24 (by decide))
        (↑(isUnit_pentagonalSeries (R := R)).unit *
          ↑(isUnit_pentagonalSeries (R := R)).unit⁻¹ : R⟦X⟧) = 1 := by
      rw [Units.mul_inv, map_one]
    rwa [map_mul, (isUnit_pentagonalSeries (R := R)).unit_spec, ← thetaCharDivX_chi12] at hmul0
  have hun :
      (expand 24 (by decide) (↑(isUnit_pentagonalSeries (R := R)).unit⁻¹ : R⟦X⟧)) =
        ↑(isUnit_thetaCharDivX R (chi12_one R) 0).unit⁻¹ := by
    calc expand 24 (by decide) (↑(isUnit_pentagonalSeries (R := R)).unit⁻¹ : R⟦X⟧)
        = (↑(isUnit_thetaCharDivX R (chi12_one R) 0).unit⁻¹ *
            ↑(isUnit_thetaCharDivX R (chi12_one R) 0).unit) *
            expand 24 (by decide) (↑(isUnit_pentagonalSeries (R := R)).unit⁻¹ : R⟦X⟧) := by
          rw [Units.inv_mul, one_mul]
      _ = ↑(isUnit_thetaCharDivX R (chi12_one R) 0).unit⁻¹ *
            (thetaCharDivX R (chi12 R) 0 *
              expand 24 (by decide) (↑(isUnit_pentagonalSeries (R := R)).unit⁻¹ : R⟦X⟧)) := by
          rw [h1, mul_assoc]
      _ = ↑(isUnit_thetaCharDivX R (chi12_one R) 0).unit⁻¹ := by rw [hmul, mul_one]
  rw [generalizedR_def, Nat.add_zero, thetaCharDivX_chi12_even, ← hun, ← map_mul, ramanujanV_def]

end SpecializationsAndJacobi

section Theorem1_1

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Generating series $\sum_{t \ge 0} (-1)^t U_{2t}(q) \frac{Y^{2t+1}}{(2t+1)!}$
in `(R⟦q⟧)⟦Y⟧`. -/
noncomputable def uGenSeriesR : PowerSeries (R⟦X⟧) :=
  mk fun m ↦ if Odd m then
    (-1 : R⟦X⟧) ^ (m / 2) * ramanujanUSeries R (m / 2) *
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
  else 0

theorem uGenSeriesR_def :
    uGenSeriesR R = mk fun m ↦ if Odd m then
      (-1 : R⟦X⟧) ^ (m / 2) * ramanujanUSeries R (m / 2) *
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
    else 0 := by rw [uGenSeriesR]

@[simp]
theorem coeff_uGenSeriesR (m : ℕ) :
    coeff m (uGenSeriesR R) = if Odd m then
      (-1 : R⟦X⟧) ^ (m / 2) * ramanujanUSeries R (m / 2) *
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
    else 0 := by rw [uGenSeriesR_def, coeff_mk]

/-- Generating series $\sum_{t \ge 0} (-1)^t V_{2t}(q) \frac{Y^{2t}}{(2t)!}$
in `(R⟦q⟧)⟦Y⟧`. -/
noncomputable def vGenSeriesR : PowerSeries (R⟦X⟧) :=
  mk fun m ↦ if Even m then
    (-1 : R⟦X⟧) ^ (m / 2) * ramanujanV R (m / 2) *
      C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
  else 0

theorem vGenSeriesR_def :
    vGenSeriesR R = mk fun m ↦ if Even m then
      (-1 : R⟦X⟧) ^ (m / 2) * ramanujanV R (m / 2) *
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
    else 0 := by rw [vGenSeriesR]

@[simp]
theorem coeff_vGenSeriesR (m : ℕ) :
    coeff m (vGenSeriesR R) = if Even m then
      (-1 : R⟦X⟧) ^ (m / 2) * ramanujanV R (m / 2) *
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹))
    else 0 := by rw [vGenSeriesR_def, coeff_mk]

/-- **Theorem 1.1 (1)** (algebraic denominator form):
$\left(\sum_{n \ge 0} (-1)^n (2n+1) q^{n(n+1)/2}\right)
  \sum_{t \ge 0} (-1)^t U_{2t}(q) \frac{Y^{2t+1}}{(2t+1)!}
= \sum_{n \ge 1} \chi_{-4}(n) q^{(n^2 - 1)/8} \sin(n Y)$. -/
theorem genFunctionRamanujan_U_mul_denom :
    C (jacobiCubeSeries R) * uGenSeriesR R =
      mk fun m ↦ if Odd m then
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
          jacobiOddMomentSeries R (m / 2)
      else 0 := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_C_mul, coeff_uGenSeriesR, coeff_mk]
  split_ifs with hm
  · calc jacobiCubeSeries R *
          ((-1 : R⟦X⟧) ^ (m / 2) * ramanujanUSeries R (m / 2) *
            C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)))
        = C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
            (jacobiCubeSeries R * ramanujanUSeries R (m / 2)) := by ring
      _ = C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
            jacobiOddMomentSeries R (m / 2) := by
          rw [jacobiCubeSeries_mul_ramanujanUSeries]
  · simp

/-- **Theorem 1.1 (1)** (`(q; q)_∞^3` form in `(R⟦q⟧)⟦Y⟧`):
$(q; q)_\infty^3 \sum_{t \ge 0} (-1)^t U_{2t}(q) \frac{Y^{2t+1}}{(2t+1)!}
= \sum_{n \ge 1} \chi_{-4}(n) q^{(n^2 - 1)/8} \sin(n Y)$. -/
theorem genFunctionRamanujan_U [TopologicalSpace R] [T2Space R] :
    C ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) ^ 3) * uGenSeriesR R =
      mk fun m ↦ if Odd m then
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
          jacobiOddMomentSeries R (m / 2)
      else 0 := by
  rw [WithPiTopology.tprod_one_sub_X_pow, pentagonalSeries_cube_eq_jacobiCubeSeries]
  exact genFunctionRamanujan_U_mul_denom R

/-- **Theorem 1.1 (1)** (expanded `q^{n^2 - 1}` / `Θ̃(χ_{-4}; q)` form):
$\tilde{\Theta}(\chi_{-4}; q)
  \sum_{t \ge 0} (-1)^t U_{2t}(q^8) \frac{Y^{2t+1}}{(2t+1)!}
= \sum_{n \ge 1} \chi_{-4}(n) q^{n^2 - 1} \sin(n Y)$. -/
theorem genFunctionRamanujan_U_expand_eight :
    C (thetaCharDivX R (chiNeg4 R) 1) *
      PowerSeries.map (PowerSeries.expand 8 (by decide)).toRingHom (uGenSeriesR R) =
    thetaSinDivXSeries R (chiNeg4 R) 1 := by
  have hmap : PowerSeries.map (PowerSeries.expand 8 (by decide)).toRingHom (uGenSeriesR R) =
      genSeriesR R (chiNeg4_one R) 1 := by
    refine PowerSeries.ext fun m ↦ ?_
    rw [coeff_map, coeff_uGenSeriesR, coeff_genSeriesR]
    split_ifs with hm
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_neg, map_one,
        generalizedR_chiNeg4, expand_C]
    · simp
  rw [hmap]
  exact genFunction_trig R (chiNeg4_one R) 1

/-- **Theorem 1.1 (2)** (algebraic pentagonal-denominator form):
$\left(\sum_{n \in \mathbb{Z}} (-1)^n q^{n(3n+1)/2}\right)
  \sum_{t \ge 0} (-1)^t V_{2t}(q) \frac{Y^{2t}}{(2t)!}
= \sum_{n \ge 1} \chi_{12}(n) q^{(n^2 - 1)/24} \cos(n Y)$. -/
theorem genFunctionRamanujan_V_mul_denom :
    C (pentagonalSeries R) * vGenSeriesR R =
      mk fun m ↦ if Even m then
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
          ramanujanVNum R (m / 2)
      else 0 := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_C_mul, coeff_vGenSeriesR, coeff_mk]
  split_ifs with hm
  · rw [ramanujanV_def]
    calc pentagonalSeries R *
          ((-1 : R⟦X⟧) ^ (m / 2) *
            (ramanujanVNum R (m / 2) * ↑(isUnit_pentagonalSeries (R := R)).unit⁻¹) *
            C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)))
        = C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
            ramanujanVNum R (m / 2) *
            (pentagonalSeries R * ↑(isUnit_pentagonalSeries (R := R)).unit⁻¹) := by ring
      _ = C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
            ramanujanVNum R (m / 2) := by
          conv_lhs => arg 2; arg 1; rw [← (isUnit_pentagonalSeries (R := R)).unit_spec]
          rw [Units.mul_inv, mul_one]
  · simp

/-- **Theorem 1.1 (2)** (`(q; q)_∞` form in `(R⟦q⟧)⟦Y⟧`):
$(q; q)_\infty \sum_{t \ge 0} (-1)^t V_{2t}(q) \frac{Y^{2t}}{(2t)!}
= \sum_{n \ge 1} \chi_{12}(n) q^{(n^2 - 1)/24} \cos(n Y)$. -/
theorem genFunctionRamanujan_V [TopologicalSpace R] [T2Space R] :
    C (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1))) * vGenSeriesR R =
      mk fun m ↦ if Even m then
        C (algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) * (-1 : R⟦X⟧) ^ (m / 2) *
          ramanujanVNum R (m / 2)
      else 0 := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
  exact genFunctionRamanujan_V_mul_denom R

/-- **Theorem 1.1 (2)** (expanded `q^{n^2 - 1}` / `Θ̃(χ_{12}; q)` form):
$\tilde{\Theta}(\chi_{12}; q)
  \sum_{t \ge 0} (-1)^t V_{2t}(q^{24}) \frac{Y^{2t}}{(2t)!}
= \sum_{n \ge 1} \chi_{12}(n) q^{n^2 - 1} \cos(n Y)$. -/
theorem genFunctionRamanujan_V_expand_twentyfour :
    C (thetaCharDivX R (chi12 R) 0) *
      PowerSeries.map (PowerSeries.expand 24 (by decide)).toRingHom (vGenSeriesR R) =
    thetaCosDivXSeries R (chi12 R) := by
  have h := congrArg (PowerSeries.map (PowerSeries.expand 24 (by decide)).toRingHom)
    (genFunctionRamanujan_V_mul_denom R)
  rw [map_mul, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← thetaCharDivX_chi12] at h
  simp only [AlgHom.toRingHom_eq_coe] at h ⊢
  rw [h]
  refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_map, coeff_mk, coeff_thetaCosDivXSeries]
  split_ifs with hm
  · obtain ⟨t, rfl⟩ := hm
    rw [show (t + t) / 2 = t by omega, ← two_mul, thetaCharDivX_chi12_even]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_neg, map_one, expand_C]
  · simp

end Theorem1_1

end Papers.arxiv_2407_08437

end
